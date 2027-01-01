"""Check the example package inventory and its imports from the production packages."""

from pathlib import Path
import tomllib

import pytest

from tests.test_concept_dag import DOMAIN, PUBLIC_CORE, PUBLIC_DOMAIN, imports

ROOT: Path = Path(__file__).resolve().parents[1]
MODEL: str = "Belay.Sqlite.Model."
CONFORMANCE: str = "VerifierConformance."
ALLOWED_EXTERNAL_PREFIXES: tuple[str, ...] = ("Init.",)
"""Standard Lean prelude module prefixes that example modules may import directly."""
PUBLIC_ROOTS: frozenset[str] = frozenset({
    *PUBLIC_CORE, *PUBLIC_DOMAIN, "Belay.Sqlite.Model", MODEL + "Exec", MODEL + "Finders", MODEL + "Codec", "VerifierConformance"
})
"""Production library entry points that examples may import."""
pytestmark: list[pytest.MarkDecorator] = [pytest.mark.unit, pytest.mark.timeout(5)]


def modules(package: Path) -> dict[str, Path]:
    """Map each source module to its file and skip Lake's generated files."""
    assert package.is_dir(), f"Missing package directory {package}"
    found: dict[str, Path] = {}
    for folder, children, names in package.walk():
        if ".lake" in children:
            children.remove(".lake")
        for name in names:
            if name.endswith(".lean"):
                path = folder / name
                found[".".join(path.relative_to(package).with_suffix("").parts)] = path
    return found


def is_production_example(module: str) -> bool:
    """Identify examples and shared example fixtures that belong in the test package."""
    return module.endswith(("Examples", ".ExampleSupport")) or module.startswith(MODEL + "Queries.Fixtures.")


def check_package(package: Path, production: set[str]) -> None:
    """Check that Lake builds each example and that each import has an allowed source."""
    sources = modules(package)
    config = tomllib.loads((package / "lakefile.toml").read_text())
    library, = (entry for entry in config["lean_lib"] if entry["name"] == "ModelExamples")
    listed: list[str] = library["globs"]
    assert listed == sorted(sources), (
        f"{package}/lakefile.toml: list all example modules in sorted order. "
        f"Missing {sorted(sources.keys() - listed)}. Extra {sorted(set(listed) - sources.keys())}."
    )
    for module, path in sources.items():
        for dependency, _, _ in imports(path.read_text()):
            if dependency in sources or dependency.startswith(ALLOWED_EXTERNAL_PREFIXES):
                continue
            assert dependency in PUBLIC_ROOTS and dependency in production and not is_production_example(dependency), (
                f"{module}: forbidden import {dependency}"
            )


def test_model_examples() -> None:
    """The example library builds every example and imports only siblings and allowed libraries."""
    production = {module for name in ("belay-core", "belay-sqlite-domain", "belay-sqlite-model", "verifier-conformance")
                  for module in modules(ROOT / "packages" / name)}
    assert not (remaining := sorted(filter(is_production_example, production))), (
        f"Move these production examples to tests/model: {remaining}"
    )
    check_package(ROOT / "tests/model", production)


def test_unlisted_example(tmp_path: Path) -> None:
    """The inventory check names an example file missing from the Lake globs."""
    (tmp_path / "lakefile.toml").write_text('[[lean_lib]]\nname = "ModelExamples"\nglobs = []\n')
    (tmp_path / "Unlisted.lean").touch()
    with pytest.raises(AssertionError, match=r"Missing \['Unlisted'\]"):
        check_package(tmp_path, set())


@pytest.mark.parametrize("dependency", [
    "Belay.Core.Nondeterminism.Laws", MODEL + "Bags.Exec", MODEL + "Bags.WindowResultsLaws", "Belay.Sqlite", "BelaySqliteText.Parser", "Unknown.Sibling",
    DOMAIN + ".Expressions.Operations", DOMAIN + ".Catalog.CatalogData", DOMAIN + ".Forms.Resolved", DOMAIN + ".Resolution.Scope.Scope",
    MODEL + "Query.Eval.QueryRun", MODEL + "Query.Finders.TieFinder",
    MODEL + "Mutation.Writes.LiteralDomain", MODEL + "Execution.Dispatch.StepSemantics", MODEL + "Execution.Exec",
    MODEL + "Certificates.Exec", DOMAIN + ".Values.Core.Names",
    MODEL + "OldExamples", DOMAIN + ".Values.Json.ExampleSupport", MODEL + "Queries.Fixtures.Helper",
    CONFORMANCE + "Schema.Dispatch.QueryOutputs", DOMAIN + ".Values.Json.Resolution",
])
def test_forbidden_import(tmp_path: Path, dependency: str) -> None:
    """`check_package` names the example and its forbidden import, including a concept leaf."""
    (tmp_path / "lakefile.toml").write_text('[[lean_lib]]\nname = "ModelExamples"\nglobs = ["Example"]\n')
    (tmp_path / "Example.lean").write_text(f"module\npublic meta import all {dependency}\n")
    with pytest.raises(AssertionError, match="forbidden import") as error:
        check_package(tmp_path, {dependency})
    assert f"Example: forbidden import {dependency}" in str(error.value)


@pytest.mark.parametrize("dependency", sorted(PUBLIC_ROOTS))
def test_public_root_import(tmp_path: Path, dependency: str) -> None:
    """The example package accepts public core, model and conformance imports."""
    (tmp_path / "lakefile.toml").write_text('[[lean_lib]]\nname = "ModelExamples"\nglobs = ["Example"]\n')
    (tmp_path / "Example.lean").write_text(f"import {dependency}\n")
    check_package(tmp_path, {dependency})
