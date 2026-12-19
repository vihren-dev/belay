"""Check directory import cycles and private concept boundaries in the Lean sources."""

from collections import defaultdict
from collections.abc import Iterator
from pathlib import Path
import json
import re

import pytest

from tests.model_run_imports_test import import_closure, skipped_token_end

ROOT: Path = Path(__file__).resolve().parents[1]
"""The repository that contains the maintained Lean packages."""
PACKAGE_ROOTS: dict[str, str] = {
    "belay-sqlite-model": "Belay.Sqlite.Model",
    "verifier-conformance": "VerifierConformance",
    "belay": "Belay.Sqlite",
}
"""The module trees whose directory edges the ratchet checks."""
MODEL = PACKAGE_ROOTS["belay-sqlite-model"]
"""The only package allowed to depend on internal model modules."""
PUBLIC_MODEL = frozenset({MODEL, MODEL + ".Exec", MODEL + ".Finders", MODEL + ".Codec"})
"""Stable model entrypoints used by external clients."""
TEAM_DIVISIONS: frozenset[str] = frozenset({"Frontend", "Programs", "Queries", "Schema", "Shared", "Tooling", "Values"})
"""In the original layout, the directory below each of these divisions identifies the team."""
BASELINE: Path = Path(__file__).with_name("concept_dag_ratchet.json")
"""Only the application package still has a directory-cycle baseline."""
CONSUMER_TREES: tuple[str, ...] = ("packages", "examples", "tests", "conformance", "skills", "tools")
"""Top-level repository trees scanned for maintained Lean consumer files."""
SKIPPED_DIRECTORIES: frozenset[str] = frozenset({"build"})
"""Non-hidden directory names excluded while walking Lean consumer trees."""
TOKEN: re.Pattern[str] = re.compile(r"(?:«[^»]+»|[\w'!?]+)(?:\.(?:«[^»]+»|[\w'!?]+))*|\S")
"""One module name, header keyword, or punctuation token."""
pytestmark: list[pytest.MarkDecorator] = [pytest.mark.unit, pytest.mark.timeout(10)]
"""All checks use only sources and a fixed directory baseline."""


def tokens(source: str) -> Iterator[str]:
    """Read header tokens on demand, skipping whitespace and nested Lean comments."""
    index = 0
    while index < len(source):
        if source[index].isspace():
            index += 1
        elif source.startswith(("--", "/-"), index):
            end = skipped_token_end(source, index)
            assert end is not None
            index = end
        else:
            token = TOKEN.match(source, index)
            assert token is not None
            yield token.group()
            index = token.end()


def imports(source: str) -> Iterator[tuple[str, bool]]:
    """Read imports up to the first body command. Record each explicit public modifier."""
    header = tokens(source)
    word = next(header, "")
    for keyword in ("module", "prelude"):
        if word == keyword:
            word = next(header, "")
    while word in {"public", "meta", "import"}:
        public = word == "public"
        if public:
            word = next(header, "")
        if word == "meta":
            word = next(header, "")
        if word != "import":
            break
        name = next(header)
        if name == "all":
            name = next(header)
        yield ".".join(part.removeprefix("«").removesuffix("»") for part in name.split(".")), public
        word = next(header, "")


def internal_problem(module: str, dependency: str, public: bool) -> str | None:
    """Identify a public import of an internal module or an importer outside its owner."""
    owner, internal, _ = dependency.partition(".Internal.")
    if internal and public:
        return f"{module}: remove public from the import of {dependency}"
    if internal and not module.startswith(owner + "."):
        return f"{module}: import the {owner} facade instead of {dependency}"
    return None


def directory(path: Path, root: Path, prefix: str) -> str:
    """Group files by team in the old divisions and by concept elsewhere, including its facade."""
    relative = path.with_suffix("").relative_to(root)
    parts = relative.parts if path.with_suffix("").is_dir() else relative.parts[:-1]
    depth = 2 if prefix == "Belay.Sqlite" and parts and parts[0] in TEAM_DIVISIONS else 1
    return ".".join((prefix, *parts[:depth]))


def cyclic_edges(edges: dict[tuple[str, str], str]) -> set[tuple[str, str]]:
    """Select each directory edge whose destination has a path back to its source."""
    graph: dict[str, list[str]] = defaultdict(list)
    for src, dst in edges:
        graph[src].append(dst)
    reached = {node: import_closure(graph, node) for node in graph}
    return {(src, dst) for src, dst in edges if src in reached.get(dst, {})}


def cycle_problems(edges: dict[tuple[str, str], str], allowed: set[tuple[str, str]]) -> list[str]:
    """Report one source import for each unexpected cyclic directory edge."""
    return [f"{src} -> {dst}: break the directory cycle at {edges[src, dst]}"
            for src, dst in sorted(cyclic_edges(edges) - allowed)]


def consumer_sources() -> Iterator[Path]:
    """Visit maintained Lean consumers, including package roots, examples and test packages."""
    yield from ROOT.glob("*.lean")
    for tree in CONSUMER_TREES:
        for folder, children, names in (ROOT / tree).walk():
            children[:] = [name for name in children if not name.startswith(".") and name not in SKIPPED_DIRECTORIES]
            yield from (folder / name for name in names if name.endswith(".lean"))


def repository_imports() -> tuple[dict[tuple[str, str], str], list[str]]:
    """Resolve directory edges in the three package trees and check each consumer for private imports."""
    directories: dict[str, str] = {}
    files: set[Path] = set()
    for package, prefix in PACKAGE_ROOTS.items():
        root = ROOT / "packages" / package / Path(*prefix.split("."))
        sources = sorted(root.rglob("*.lean"))
        assert sources, f"No Lean sources in {root}. Check the package path."
        if root.with_suffix(".lean").is_file():
            directories[prefix] = prefix
            files.add(root.with_suffix(".lean"))
        for path in sources:
            name = prefix + "." + ".".join(path.relative_to(root).with_suffix("").parts)
            directories[name] = directory(path, root, prefix)
            files.add(path)
    edges: dict[tuple[str, str], str] = {}
    problems: list[str] = []
    for path in consumer_sources():
        relative = path.relative_to(ROOT)
        module = ".".join(relative.with_suffix("").parts[2:]) if relative.parts[0] == "packages" else str(relative)
        for dep, public in imports(path.read_text()):
            if (relative.parts[:2] != ("packages", "belay-sqlite-model")
                    and dep.startswith(MODEL + ".") and dep not in PUBLIC_MODEL):
                problems.append(f"{relative} imports {dep} instead of a public model root")
            problem = internal_problem(module, dep, public)
            if problem:
                problems.append(problem)
            if path in files and dep in directories and directories[module] != directories[dep]:
                edges.setdefault((directories[module], directories[dep]), f"{module} imports {dep}")
    return edges, problems


def test_directory_imports() -> None:
    """Current package sources respect concept privacy and introduce no cyclic directory edge."""
    edges, problems = repository_imports()
    baseline: list[list[str]] = json.loads(BASELINE.read_text())
    for pair in baseline:
        assert all(name.startswith("Belay.Sqlite.") and not name.startswith("Belay.Sqlite.Model")
                   for name in pair), f"Only application cycles may have exemptions: {pair}"
    problems.extend(cycle_problems(edges, {(src, dst) for src, dst in baseline}))
    assert not problems, "\n".join(problems)


def test_new_cyclic_edge() -> None:
    """The ratchet allows removal and acyclic additions and identifies a new edge that closes a cycle."""
    edges = {("A", "B"): "A.One imports B.Two", ("B", "C"): "B.Two imports C.Three"}
    allowed = {("A", "B"), ("B", "C"), ("C", "B")}
    edges["D", "A"] = "D.One imports A.Two"
    assert cycle_problems(edges, allowed) == []
    edges["C", "A"] = "C.One imports A.Two"
    assert cycle_problems(edges, allowed) == ["C -> A: break the directory cycle at C.One imports A.Two"]


@pytest.mark.parametrize(("module", "modifier", "expected"), [
    ("Models.Other.Use", "", "import the Models.Sample facade"),
    ("Models.Sample.Use", "public meta ", "remove public"),
    ("Models.Sample.Use", "", None),
])
def test_internal_imports(module: str, modifier: str, expected: str | None) -> None:
    """Private imports stay inside their concept. A public import fails even inside the concept."""
    source = f"module\n/- /- nested -/ -/\n{modifier}import all Models.Sample.Internal.Helper\n"
    (dep, public), = imports(source)
    problem = internal_problem(module, dep, public)
    if expected is None:
        assert problem is None
    else:
        assert problem is not None and expected in problem and dep in problem
