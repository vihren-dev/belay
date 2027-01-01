"""Check the classifier's source imports independently of compiled proof reachability.

ADR 0036 D4.2 excludes every law module from Classify. The compiled dependency
audit checks individual proofs in the remaining model modules.
"""

from collections.abc import Mapping, Sequence
from pathlib import Path
import json
import re

import pytest

from tests.model_finder_imports_test import DEPS_DEADLINE_SECONDS, header_imports
from tests.runtime_fixtures import require_file
from tests.runtime_support import run_command

ROOT = Path(__file__).resolve().parents[1]
CLASSIFY = "VerifierConformance.Classify"
"""The module of the conformance run whose import closure the rule restricts."""
MODEL = "Belay.Sqlite.Model."
"""The module prefix of the model package."""
CHARACTER = re.compile(r"'(?:\\.|[^\\'\n])'")
"""A character literal, which can hold a quotation mark."""
RAW_STRING = re.compile(r'r(#*)"')
"""The start of a raw string `r#"…"#`, which ends at a quotation mark and the same hashes."""
NAME_END = re.compile(r"(?:[\w']|(?<=[\w'])[!?])\Z")
"""The end of a name: a word character, a prime, or a `!` or `?` after one (a `!` alone is the
prefix operator). A prime or an `r` after a name end is part of the name."""


def skipped_token_end(text: str, index: int) -> int | None:
    """The end of the comment, string, character literal or quoted name that starts at `index` in
    the Lean source `text`, or `None` when no such token starts there. Block comments nest."""
    after_name = NAME_END.search(text[max(index - 2, 0):index]) is not None
    if text.startswith("/-", index):
        depth, index = 1, index + 2
        while depth and index < len(text):
            pair = text[index:index + 2]
            depth += 1 if pair == "/-" else -1 if pair == "-/" else 0
            index += 2 if pair in ("/-", "-/") else 1
        return index
    if text.startswith("--", index):
        end = text.find("\n", index)
        return len(text) if end < 0 else end
    raw = None if after_name else RAW_STRING.match(text, index)
    if raw:
        end = text.find('"' + raw.group(1), raw.end())
        return len(text) if end < 0 else end + 1 + len(raw.group(1))
    if text[index] == '"':
        index += 1
        while index < len(text) and text[index] != '"':
            index += 2 if text[index] == "\\" else 1
        return index + 1
    if text[index] == "«":
        end = text.find("»", index)
        return len(text) if end < 0 else end + 1
    literal = None if after_name else CHARACTER.match(text, index)
    return literal.end() if literal else None


def import_closure(imports: Mapping[str, Sequence[str]], start: str) -> dict[str, str]:
    """Each module that `start` reaches through `imports`, with the module that imports it first
    in a search from `start` (`start` maps to itself)."""
    parents = {start: start}
    pending = [start]
    while pending:
        module = pending.pop()
        for imported in imports.get(module, ()):
            if imported not in parents:
                parents[imported] = module
                pending.append(imported)
    return parents


def run_law_problems(imports: Mapping[str, Sequence[str]]) -> list[str]:
    """Report each forbidden module and the import that brought it into the classifier."""
    parents = import_closure(imports, CLASSIFY)
    problems = [f"{module} imported by {parents[module]}" for module in sorted(parents)
                if module.endswith("Laws")]
    if MODEL + "Exec" not in imports.get(CLASSIFY, ()):
        problems.append(f"{CLASSIFY} must import {MODEL}Exec directly")
    return problems


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_classifier_excludes_laws_in_all_concepts() -> None:
    """Reject transitive model laws and direct harness laws, ignoring unrelated imports."""
    entry = MODEL + "Exec"
    core = "Belay.Core.Nondeterminism.Exec"
    law = "Belay.Core.Nondeterminism.Laws"
    assert run_law_problems({CLASSIFY: [entry], entry: [core], core: [law]}) == [f"{law} imported by {core}"]
    domain = "BelaySqliteDomain.Exec"
    law = "BelaySqliteDomain.Values.ComparisonLaws"
    assert run_law_problems({CLASSIFY: [entry], entry: [domain], domain: [law]}) == [f"{law} imported by {domain}"]
    bags = MODEL + "Bags.BagLaws"
    harness = "VerifierConformance.RunPassLaws"
    imports = {CLASSIFY: [entry, harness], entry: [bags], "Other": [MODEL + "Query.OtherLaws"]}
    assert run_law_problems(imports) == [f"{bags} imported by {entry}", f"{harness} imported by {CLASSIFY}"]
    assert run_law_problems({CLASSIFY: [entry]}) == []
    assert run_law_problems({CLASSIFY: ["Other"], "Other": [entry]}) == [
        f"{CLASSIFY} must import {entry} directly"]


def package_modules(package: Path) -> dict[str, Path]:
    """The Lean source files of the package directory `package` outside `.lake`, by module name."""
    return {".".join(path.relative_to(package).with_suffix("").parts): path
            for path in sorted(package.rglob("*.lean"))
            if ".lake" not in path.relative_to(package).parts}


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_conformance_run_imports_no_new_law_module(runtime_root: Path, lean_sysroot: Path) -> None:
    """Check all direct and transitive imports using the Lean compiler's module headers."""
    model = runtime_root / "packages/belay-sqlite-model"
    require_file(model / ".lake/build/lib/lean/Belay/Sqlite/Model.olean")
    conformance = ROOT / "packages/verifier-conformance"
    core = runtime_root / "packages/belay-core"
    require_file(core / ".lake/build/lib/lean/Belay/Core.olean")
    domain = runtime_root / "packages/belay-sqlite-domain"
    require_file(domain / ".lake/build/lib/lean/BelaySqliteDomain.olean")
    files = {**package_modules(core), **package_modules(domain), **package_modules(model), **package_modules(conformance)}
    assert "BelaySqliteDomain.Exec" in files, f"Missing domain sources in {domain}."
    assert "Belay.Core.Nondeterminism.Exec" in files, f"Missing shared sources in {core}."
    assert CLASSIFY in files and MODEL + "Exec" in files, (
        f"the sources are missing in {model} or {conformance}; check `--runtime-root`")
    result = run_command([str(lean_sysroot / "bin/lean"), "--deps-json", *map(str, files.values())],
                         cwd=ROOT, timeout=DEPS_DEADLINE_SECONDS)
    assert result.returncode == 0, result.diagnostic()
    headers = json.loads(result.stdout).get("imports")
    assert isinstance(headers, list) and len(headers) == len(files), result.stdout[:200]
    imports = {module: header_imports(path, header)
               for (module, path), header in zip(files.items(), headers, strict=True)}
    problems = run_law_problems(imports)
    assert problems == [], f"invalid classifier imports: {problems}"
