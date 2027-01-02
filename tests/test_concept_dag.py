"""Check directory import cycles and private concept boundaries in the Lean sources."""

from collections import defaultdict
from collections.abc import Iterator
from pathlib import Path
import re

import pytest

from tests.model_run_imports_test import import_closure, skipped_token_end

ROOT: Path = Path(__file__).resolve().parents[1]
PACKAGE_ROOTS: dict[str, str] = {
    "belay-core": "Belay.Core",
    "belay-sqlite-domain": "BelaySqliteDomain",
    "belay-sqlite": "BelaySqlite",
    "belay-sqlite-model": "Belay.Sqlite.Model",
    "verifier-conformance": "VerifierConformance",
    "belay": "Belay.Sqlite",
}
CONSUMER_TREES = ("packages", "examples", "tests", "conformance", "skills", "tools")
"""Maintained consumers that must respect public imports."""
GENERATED_DIRS = {"build"}  # Exclude generated Lean modules from the source inventory.
CORE = PACKAGE_ROOTS["belay-core"]
PUBLIC_CORE = frozenset(CORE + s for s in ("", ".Nondeterminism", ".Nondeterminism.Exec", ".Effects", ".Effects.Exec"))
"""Only these shared modules are available across packages."""
DOMAIN = PACKAGE_ROOTS["belay-sqlite-domain"]
PUBLIC_DOMAIN = frozenset(DOMAIN + suffix for suffix in ("", ".Exec", ".Forms.Syntax", ".Codec", ".Codec.Syntax"))
"""The domain entrypoints available to clients outside the domain and model packages."""
MODEL = PACKAGE_ROOTS["belay-sqlite-model"]
SQLITE = PACKAGE_ROOTS["belay-sqlite"]
PUBLIC_SQLITE = frozenset({SQLITE, SQLITE + ".Exec", SQLITE + ".Laws"})
"""The entry points for statement preparation, execution and their laws."""
BOUNDARIES = (
    (MODEL, {MODEL, MODEL + ".Exec", MODEL + ".Finders", MODEL + ".Codec"}, {"belay-sqlite-model"}),
    (DOMAIN, PUBLIC_DOMAIN, {"belay-sqlite-domain", "belay-sqlite-model"}),
    (SQLITE, PUBLIC_SQLITE, {"belay-sqlite"}),
)
"""Each library lists its public roots and the packages that use its implementation modules."""
TOKEN: re.Pattern[str] = re.compile(r"(?:«[^»]+»|[\w'!?]+)(?:\.(?:«[^»]+»|[\w'!?]+))*|\S")
pytestmark: list[pytest.MarkDecorator] = [pytest.mark.unit, pytest.mark.timeout(10)]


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


def imports(source: str) -> Iterator[tuple[str, bool, bool]]:
    """Read imports up to the first body command. Record both public and all modifiers."""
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
        private = name == "all"
        if private:
            name = next(header)
        yield ".".join(part.removeprefix("«").removesuffix("»") for part in name.split(".")), public, private
        word = next(header, "")


def internal_problem(module: str, dependency: str, public: bool) -> str | None:
    """Identify a public import of an internal module or an importer outside its owner."""
    owner, internal, _ = dependency.partition(".Internal.")
    if internal and public:
        return f"{module}: remove public from the import of {dependency}"
    if internal and not module.startswith(owner + "."):
        return f"{module}: import the {owner} facade instead of {dependency}"
    return None


def core_problem(relative: Path, dep: str, public: bool, private: bool) -> str | None:
    """Only non-public imports within the same core concept may use import all."""
    if not dep.startswith(CORE + ".") and dep != CORE:
        return None
    importer = relative.with_suffix("").parts
    own = importer[:2] == ("packages", "belay-core") and importer[2:5] == tuple(dep.split(".")[:3])
    if private and (public or not own):
        return f"{relative}: remove all from the import of {dep}"
    if not own and dep not in PUBLIC_CORE:
        return f"{relative}: use a public core facade instead of {dep}"
    return None


def directory(path: Path, root: Path, prefix: str) -> str:
    """Group each concept with its facade and any navigation subdirectories."""
    relative = path.with_suffix("").relative_to(root)
    parts = relative.parts if path.with_suffix("").is_dir() else relative.parts[:-1]
    return ".".join((prefix, *parts[:1]))


def cyclic_edges(edges: dict[tuple[str, str], str]) -> set[tuple[str, str]]:
    """Select each directory edge whose destination has a path back to its source."""
    graph: dict[str, list[str]] = defaultdict(list)
    for src, dst in edges:
        graph[src].append(dst)
    reached = {node: import_closure(graph, node) for node in graph}
    return {(src, dst) for src, dst in edges if src in reached.get(dst, {})}


def cycle_problems(edges: dict[tuple[str, str], str]) -> list[str]:
    """Report one source import for each unexpected cyclic directory edge."""
    return [f"{src} -> {dst}: break the directory cycle at {edges[src, dst]}"
            for src, dst in sorted(cyclic_edges(edges))]


def consumer_sources() -> Iterator[Path]:
    """Visit maintained Lean consumers, including package roots, examples and test packages."""
    yield from ROOT.glob("*.lean")
    for tree in CONSUMER_TREES:
        for folder, children, names in (ROOT / tree).walk():
            children[:] = [name for name in children if not name.startswith(".") and name not in GENERATED_DIRS]
            yield from (folder / name for name in names if name.endswith(".lean"))


def repository_imports() -> tuple[dict[tuple[str, str], str], list[str]]:
    """Resolve directory edges in the package trees and check each consumer for private imports."""
    directories: dict[str, str] = {}
    for package, prefix in PACKAGE_ROOTS.items():
        root = ROOT / "packages" / package / Path(*prefix.split("."))
        sources = sorted(root.rglob("*.lean"))
        assert sources, f"No Lean sources in {root}. Check the package path."
        if root.with_suffix(".lean").is_file():
            directories[prefix] = prefix
        for path in sources:
            name = prefix + "." + ".".join(path.relative_to(root).with_suffix("").parts)
            directories[name] = directory(path, root, prefix)
    edges: dict[tuple[str, str], str] = {}
    problems: list[str] = []
    for path in consumer_sources():
        relative = path.relative_to(ROOT)
        package = relative.parts[1] if relative.parts[0] == "packages" else ""
        module = ".".join(relative.with_suffix("").parts[2:]) if relative.parts[0] == "packages" else str(relative)
        for dep, public, private in imports(path.read_text()):
            for prefix, roots, owners in BOUNDARIES:
                if package not in owners and dep.startswith(prefix + ".") and dep not in roots:
                    problems.append(f"{relative} imports {dep} instead of a public {prefix} root")
            problem = core_problem(relative, dep, public, private) or internal_problem(module, dep, public)
            if problem:
                problems.append(problem)
            if module in directories and dep in directories and directories[module] != directories[dep]:
                edges.setdefault((directories[module], directories[dep]), f"{module} imports {dep}")
    return edges, problems


def test_directory_imports() -> None:
    """Current package sources respect concept privacy and introduce no cyclic directory edge."""
    edges, problems = repository_imports()
    problems.extend(cycle_problems(edges))
    assert not problems, "\n".join(problems)


def test_all_cyclic_edges_are_reported() -> None:
    """Every edge on a cycle is an error, even when other edges are acyclic."""
    edges = {("A", "B"): "A.One imports B.Two", ("B", "C"): "B.Two imports C.Three",
             ("D", "A"): "D.One imports A.Two"}
    assert cycle_problems(edges) == []
    edges["C", "A"] = "C.One imports A.Two"
    assert cycle_problems(edges) == [
        "A -> B: break the directory cycle at A.One imports B.Two",
        "B -> C: break the directory cycle at B.Two imports C.Three",
        "C -> A: break the directory cycle at C.One imports A.Two",
    ]


@pytest.mark.parametrize(("module", "modifier", "expected"), [
    ("Models.Other.Use", "", "import the Models.Sample facade"),
    ("Models.Sample.Use", "public meta ", "remove public"),
    ("Models.Sample.Use", "", None),
])
def test_internal_imports(module: str, modifier: str, expected: str | None) -> None:
    """Private imports stay inside their concept. A public import fails even inside the concept."""
    source = f"module\n/- /- nested -/ -/\n{modifier}import all Models.Sample.Internal.Helper\n"
    (dep, public, _), = imports(source)
    problem = internal_problem(module, dep, public)
    assert (problem is None) == (expected is None)
    assert expected is None or (problem is not None and expected in problem and dep in problem)
