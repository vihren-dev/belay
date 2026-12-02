"""The conformance run imports no file of laws of the query steps, the evaluation or the dispatch.

The run of the conformance harness classifies each case with the module
`VerifierConformance.Tooling.Conformance.Classify`, and each mutant of the mutant suites builds
only the import closure of that module. A law file in the closure makes each mutant build longer
and lets an edit of a law break the run. So no module of the directories `Queries/Steps`,
`Queries/Evaluation` and `Schema/Dispatch` of the model in the closure declares a theorem (ADR
0035, slice 2): the definitions that the run evaluates are in definition files, and their laws
are in other files. The modules in `EARLIER_LAW_MODULES` were in the closure with their small
lemmas before slice 2; the list only gets shorter, and the test names an entry that the rule no
longer needs. The kernel test asks the pinned compiler for the imports of all source files of the
built model package and of the conformance package in one call (`lean --deps-json`); the unit
tests check the rule on a map of imports and the theorem match on text.
"""

from collections.abc import Collection, Mapping, Sequence
from pathlib import Path
import json
import re

import pytest

from tests.model_finder_imports_test import DEPS_DEADLINE_SECONDS, header_imports
from tests.runtime_fixtures import require_file
from tests.runtime_support import run_command

ROOT = Path(__file__).resolve().parents[1]
CLASSIFY = "VerifierConformance.Tooling.Conformance.Classify"
"""The module of the conformance run whose import closure the rule restricts."""
MODEL = "Belay.Sqlite.Model."
"""The module prefix of the model package."""
LAW_FREE_DIRECTORIES = ("Queries.Steps.", "Queries.Evaluation.", "Schema.Dispatch.")
"""The module prefixes, below `MODEL`, of the directories whose modules in the closure declare
no theorem."""
EARLIER_LAW_MODULES = frozenset(MODEL + name for name in (
    "Queries.Evaluation.Comparison", "Queries.Evaluation.ExprFault", "Queries.Evaluation.GroupRow",
    "Queries.Evaluation.QueryWindow", "Queries.Evaluation.Scalar", "Queries.Evaluation.Truth",
    "Schema.Dispatch.QueryFunctions", "Schema.Dispatch.Subqueries",
    "Schema.Dispatch.ViewTableInfo"))
"""The modules that were in the closure with a theorem before slice 2 of ADR 0035: evaluator and
dispatch definitions with a few lemmas, mostly `simp` lemmas, beside them."""
THEOREM = re.compile(r"(?<![\w.'])theorem(?![\w'!?])")
"""The keyword `theorem`, which no identifier can be; `lean_code` removes the quoted names
`«…»`."""
CHARACTER = re.compile(r"'(?:\\.|[^\\'\n])'")
"""A character literal, which can hold a quotation mark."""
RAW_STRING = re.compile(r'r(#*)"')
"""The start of a raw string `r#"…"#`, which ends at a quotation mark and the same hashes."""
NAME_END = re.compile(r"(?:[\w']|(?<=[\w'])[!?])$")
"""The end of a name before a position: a word character, a prime, or a `!` or `?` after one. A
`!` alone is the prefix operator. A prime or an `r` after a name end is part of the name."""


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


def lean_code(text: str) -> str:
    """The Lean source `text` with a space for each comment, docstring, string, character literal
    and quoted name (`skipped_token_end`), which can hold the word `theorem`; the space keeps the
    tokens on its two sides apart."""
    kept: list[str] = []
    index = 0
    while index < len(text):
        end = skipped_token_end(text, index)
        kept.append(text[index] if end is None else " ")
        index = index + 1 if end is None else end
    return "".join(kept)


def declares_theorem(text: str) -> bool:
    """Whether the Lean source `text` declares a theorem: the keyword `theorem` (`THEOREM`) is in
    its code (`lean_code`), at any indentation and after any attributes and modifiers."""
    return THEOREM.search(lean_code(text)) is not None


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


def run_law_problems(imports: Mapping[str, Sequence[str]], law_modules: Collection[str],
                     exempt: Collection[str] = EARLIER_LAW_MODULES) -> list[str]:
    """Each module in the closure of `CLASSIFY` below a prefix of `LAW_FREE_DIRECTORIES` that is in
    `law_modules`, the modules that declare a theorem, and not in `exempt`, with the module that
    imports it; and each module of `exempt` that is no longer in the closure or declares no
    theorem. `imports` maps each module to the modules of its header."""
    parents = import_closure(imports, CLASSIFY)
    restricted = {module for module in parents if module.startswith(MODEL)
                  and module[len(MODEL):].startswith(LAW_FREE_DIRECTORIES)}
    problems = [f"{module} declares a theorem and {parents[module]} imports it"
                for module in sorted(restricted & set(law_modules) - set(exempt))]
    problems += [f"{module} is not a law module of the closure; remove it from EARLIER_LAW_MODULES"
                 for module in sorted(set(exempt) - (restricted & set(law_modules)))]
    return problems


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_problems_name_a_new_law_module_and_a_stale_entry() -> None:
    """`run_law_problems` names a law module of the query steps that the closure reaches through a
    definition file, and an earlier entry that the closure no longer reaches; it accepts a law
    module outside the closure, a law module of another directory and the earlier entries."""
    steps, laws = MODEL + "Queries.Steps.Block", MODEL + "Queries.Steps.BlockLaws"
    kept, stale = MODEL + "Queries.Evaluation.Kept", MODEL + "Schema.Dispatch.Stale"
    imports = {CLASSIFY: [steps, MODEL + "Bags.BagLaws", kept], steps: [laws],
               MODEL + "Queries.Steps.Other": [MODEL + "Queries.Steps.OtherLaws"]}
    law_modules = {laws, MODEL + "Bags.BagLaws", MODEL + "Queries.Steps.OtherLaws", kept, stale}
    assert run_law_problems(imports, law_modules, {kept, stale}) == [
        f"{laws} declares a theorem and {steps} imports it",
        f"{stale} is not a law module of the closure; remove it from EARLIER_LAW_MODULES"]


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_theorem_match_sees_attributes_and_modifiers() -> None:
    """`declares_theorem` finds a theorem after attributes and modifiers and at any indentation,
    and not the word in a docstring, a nested block comment, a line comment, a string, a quoted
    name or a name."""
    assert declares_theorem("@[simp] theorem a : True := trivial")
    assert declares_theorem("def b := 1\nprivate theorem c : True := trivial")
    assert declares_theorem("section\n  @[simp]\n  protected theorem d : True := trivial")
    assert declares_theorem("def e := '\"'\ntheorem f : True := trivial")
    assert not declares_theorem("/-- A doc.\ntheorem says. -/\ndef g := 1")
    assert not declares_theorem("/- /- nested -/\ntheorem h : True := trivial -/\ndef i := 1")
    assert not declares_theorem("def j := \"theorem\" -- theorem\ndef theorem_k := j.theorems")
    assert declares_theorem("private/- note -/theorem l : True := trivial")
    assert declares_theorem('def m := r#"""#\ntheorem n : True := trivial')
    assert declares_theorem('def o := !r#"""#.isEmpty\ntheorem p : True := trivial')
    assert not declares_theorem("def q! := 'x'\ndef r? := q!'")
    assert not declares_theorem("def «a theorem name» := 1")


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
    """No module of the query steps, the evaluation or the dispatch in the closure of `CLASSIFY`
    declares a theorem, except `EARLIER_LAW_MODULES` (`run_law_problems`). The imports come from
    `lean --deps-json` over the built model package of the runtime root and the conformance
    package of the repository, which has no copy in the runtime root."""
    model = runtime_root / "packages/belay-sqlite-model"
    require_file(model / ".lake/build/lib/lean/Belay/Sqlite/Model.olean")
    conformance = ROOT / "packages/verifier-conformance"
    files = {**package_modules(model), **package_modules(conformance)}
    assert CLASSIFY in files and MODEL + "Queries.Steps.BlockListable" in files, (
        f"the sources are missing in {model} or {conformance}; check `--runtime-root`")
    result = run_command([str(lean_sysroot / "bin/lean"), "--deps-json", *map(str, files.values())],
                         cwd=ROOT, timeout=DEPS_DEADLINE_SECONDS)
    assert result.returncode == 0, result.diagnostic()
    headers = json.loads(result.stdout).get("imports")
    assert isinstance(headers, list) and len(headers) == len(files), result.stdout[:200]
    imports = {module: header_imports(path, header)
               for (module, path), header in zip(files.items(), headers, strict=True)}
    law_modules = {module for module, path in files.items() if declares_theorem(path.read_text())}
    problems = run_law_problems(imports, law_modules)
    assert problems == [], f"the conformance run imports law modules: {problems}"
