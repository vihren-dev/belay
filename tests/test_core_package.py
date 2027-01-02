"""Check the inventory, engine independence and facade boundaries of the shared Lean library."""

import json
from os.path import normpath
from pathlib import Path
import re
import tomllib

import pytest

from tests.model_run_imports_test import import_closure, package_modules as source_modules
from tests.test_concept_dag import (CORE, DOMAIN, PUBLIC_CORE, PUBLIC_DOMAIN, PUBLIC_SQLITE, ROOT, SQLITE,
                                    core_problem, imports, tokens)
from tools.sync_model_lakefile import package_modules

PACKAGE = ROOT / "packages/belay-core"
"""The shared package has no external package requirements."""
pytestmark: list[pytest.MarkDecorator] = [pytest.mark.unit, pytest.mark.timeout(5)]


def test_core_package() -> None:
    """Check packages/belay-core for missing exports and accidental engine dependencies."""
    config = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    assert not config.get("require"), "Keep engine and third-party dependencies out of belay-core."
    library, = config["lean_lib"]
    assert library["name"] == CORE
    modules = package_modules(PACKAGE)
    assert library["globs"] == sorted(modules)
    assert PUBLIC_CORE <= modules
    graph: dict[str, list[str]] = {}
    exported: dict[str, list[str]] = {}
    for module in modules:
        source = (PACKAGE / (module.replace(".", "/") + ".lean")).read_text()
        assert next(tokens(source), "") == "module", f"{module} must use the Lean module system."
        graph[module] = []
        exported[module] = []
        for dependency, public, _ in imports(source):
            if dependency == "Init" or dependency.startswith("Init."):
                continue
            assert dependency in modules, f"{module} imports {dependency} outside the shared library."
            graph[module].append(dependency)
            if public:
                exported[module].append(dependency)
    assert set(import_closure(graph, CORE)) == modules
    assert PUBLIC_CORE <= set(import_closure(exported, CORE))


def test_domain_package() -> None:
    """Check that the domain keeps transport optional and executable imports free of laws."""
    package = ROOT / "packages/belay-sqlite-domain"
    config = tomllib.loads((package / "lakefile.toml").read_text())
    assert config["name"] == "belaySqliteDomain"
    assert not config.get("require"), "Keep package dependencies out of belay-sqlite-domain."
    library, = config["lean_lib"]
    assert library["name"] == DOMAIN
    assert set(library["roots"]) == PUBLIC_DOMAIN
    assert len(library["roots"]) == len(PUBLIC_DOMAIN)
    modules = set(source_modules(package))
    assert library["globs"] == sorted(modules)
    assert PUBLIC_DOMAIN <= modules
    codecs = {DOMAIN + ".Codec", DOMAIN + ".Codec.Syntax"}
    transport = {"Lean.Data.Json.FromToJson.Basic", "Lean.Expr", "Lean.Level",
                 "Lean.ToExpr", "Lean.DocString.Syntax", "Lean.Parser.Term"}
    graph: dict[str, list[str]] = {}
    for module in modules:
        source = (package / (module.replace(".", "/") + ".lean")).read_text()
        graph[module] = []
        for dependency, _, _ in imports(source):
            if dependency.partition(".")[0] == "Init" or dependency == "Lean.Meta.Tactic.Simp.RegisterCommand":
                continue
            if module in codecs and dependency in transport:
                continue
            assert dependency in modules, f"{module} imports {dependency} outside the SQLite domain."
            graph[module].append(dependency)
    assert set(import_closure(graph, DOMAIN)) == modules - codecs
    assert codecs <= set(import_closure(graph, DOMAIN + ".Codec"))
    executable = import_closure(graph, DOMAIN + ".Exec")
    assert not {module for module in executable if module.endswith("Laws")}
    assert codecs.union({DOMAIN}).isdisjoint(executable)


def test_sqlite_dependencies() -> None:
    """Keep the replacement engine independent of the reference and pin both libraries to one checkout."""
    package = ROOT / "packages/belay-sqlite"
    config = tomllib.loads((package / "lakefile.toml").read_text())
    dependencies = {dep["name"]: dep for dep in config["require"]}
    assert set(dependencies) == {"belaySqliteDomain", "belayRelational"}
    assert dependencies["belaySqliteDomain"]["path"] == "../belay-sqlite-domain"
    pin = dependencies["belayRelational"]
    assert re.fullmatch("[0-9a-f]{40}", pin["rev"])
    manifest = json.loads((package / "lake-manifest.json").read_text())
    assert {dep["name"] for dep in manifest["packages"]} == dependencies.keys() | {"belayFoundations"}
    locked, = [dep for dep in manifest["packages"] if dep["name"] == pin["name"]]
    assert locked["type"] == "git" and locked["rev"] == locked["inputRev"] == pin["rev"]
    assert locked["url"] == pin["git"] == "https://github.com/vihren-dev/belay"
    assert locked["subDir"] == pin["subDir"] == "packages/belay-relational"
    foundations, = [dep for dep in manifest["packages"] if dep["name"] == "belayFoundations"]
    assert foundations["type"] == "path" and foundations["inherited"]
    checkout = Path(manifest["packagesDir"]) / pin["name"]
    assert Path(normpath(foundations["dir"])) == checkout / "packages/belay-foundations"


def test_preparation_package() -> None:
    """Check that BelaySqlite exposes its sources and keeps executable imports free of laws."""
    package = ROOT / "packages/belay-sqlite"
    config = tomllib.loads((package / "lakefile.toml").read_text())
    library, = config["lean_lib"]
    assert library["name"] == SQLITE and set(library["roots"]) == PUBLIC_SQLITE
    sources = source_modules(package)
    assert PUBLIC_SQLITE <= sources.keys()
    graph: dict[str, list[str]] = {}
    for module, path in sources.items():
        graph[module] = [dep for dep, _, _ in imports(path.read_text()) if dep.partition(".")[0] != "Init"]
        for dep in graph[module]:
            if dep.partition(".")[0] in {"BelayFoundations", "BelayRelational"}:
                continue
            assert dep in sources or dep in {DOMAIN, DOMAIN + ".Exec"}, f"{module} imports {dep}"
    assert sources.keys() <= set(import_closure(graph, SQLITE))
    executable = import_closure(graph, SQLITE + ".Exec")
    assert DOMAIN + ".Exec" in executable and "BelayFoundations.Core" in executable
    assert "BelayFoundations.Interpret" not in executable
    assert DOMAIN not in executable
    assert not {module for module in executable if module.endswith("Laws")}


@pytest.mark.parametrize(("consumer", "statement", "error"), [
    ("belay-sqlite-model/Belay/Sqlite/Model/Bags.lean", "public import Belay.Core.Nondeterminism.Exec", None),
    ("belay-sqlite-model/Belay/Sqlite/Model/Bags.lean", "import Belay.Core.Nondeterminism.Laws", "facade"),
    ("belay/Belay/Sqlite.lean", "import all Belay.Core.Nondeterminism.Exec", "remove all"),
    ("belay-core/Belay/Core/Nondeterminism/Laws.lean", "import all Belay.Core.Nondeterminism.Exec", None),
    ("belay-core/Belay/Core/Nondeterminism/Laws.lean", "public import all Belay.Core.Nondeterminism.Exec", "remove all"),
    ("belay-core/Belay/Core/Effects.lean", "import Belay.Core.Nondeterminism.Execution", "facade"),
])
def test_core_privacy(consumer: str, statement: str, error: str | None) -> None:
    """Exercise core_problem to prevent imports that bypass public facades across concepts."""
    entry, = imports(f"module\n{statement}\n")
    problem = core_problem(Path("packages", consumer), *entry)
    if error is None:
        assert problem is None
    else:
        assert problem and error in problem and consumer in problem
