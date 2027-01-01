"""Structural model facts compile from the core, the domain, the model and Lean's prelude alone.

The packages Nix suite caches this check with its other tests. Its inputs include the model
sources, the pinned compiler, the test harness and the installed packages that the suite checks.
"""

from collections.abc import Callable
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import threading

import pytest

from tests.runtime_support import run_command

ROOT = Path(__file__).resolve().parents[1]
PACKAGE_BY_MODULE_ROOT = {
    "Belay.Core": ROOT / "packages/belay-core",
    "BelaySqliteDomain": ROOT / "packages/belay-sqlite-domain",
    "Belay.Sqlite.Model": ROOT / "packages/belay-sqlite-model",
}
"""The package roots that own the structural model source files."""
MODEL_ROOTS = (
    "Belay.Core",
    "BelaySqliteDomain.Catalog.DropShapeLaws",
    "BelaySqliteDomain.Catalog.TableMutationLaws",
    "BelaySqliteDomain.Catalog.StoredCellLaws",
    "BelaySqliteDomain.Catalog.CatalogLookupLaws",
    "Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws",
    "Belay.Sqlite.Model.Mutation.Ddl.TableExtensionLaws",
    "Belay.Sqlite.Model.Execution.Claims.BodyConformanceLaws",
)
"""Mixed-file facts and conformance laws must have a structural import closure."""
ALLOWED_EXTERNAL_IMPORT_ROOTS = {"Init"}
"""The core model uses only Lean's prelude, without `Std` or the Lean compiler API."""
COMPILE_WORKERS = 4
"""Bound the parallel `lean` processes, so that the check does not crowd out other suites."""
MODULE_TIMEOUT_SECONDS = 90
"""`Queries.Evaluation.Scalar` alone took 26 s with four parallel compilations on a loaded host."""


IMPORT_LINE_PATTERN: re.Pattern[str] = re.compile(r"(?m)^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?(.+)$")
"""Match plain and Lean `module` import statements, capturing the imported module list."""


def source_imports(text: str) -> list[str]:
    """Return every module name imported in `text`, including `public`, `meta`, and `all` forms."""
    return [dependency for line in IMPORT_LINE_PATTERN.findall(text) for dependency in line.partition("--")[0].split()]


def module_source(module: str) -> Path:
    """Locate a source in its owning package before copying the isolated closure."""
    package = next(package for root, package in PACKAGE_BY_MODULE_ROOT.items()
                   if module == root or module.startswith(root + "."))
    return package / (module.replace(".", "/") + ".lean")


def model_closure() -> dict[str, set[str]]:
    """Map each model module of the closure to its model imports; reject other Lean dependencies."""
    imports: dict[str, set[str]] = {}
    active: set[str] = set()

    def visit(module: str) -> None:
        """Follow source imports once and fail on a cycle instead of truncating the closure."""
        if module in imports:
            return
        assert module not in active, f"Model import cycle: {module}"
        active.add(module)
        source = module_source(module)
        dependencies: set[str] = set()
        for dependency in source_imports(source.read_text()):
            if any(dependency == root or dependency.startswith(root + ".") for root in PACKAGE_BY_MODULE_ROOT):
                visit(dependency)
                dependencies.add(dependency)
            else:
                assert dependency.split(".")[0] in ALLOWED_EXTERNAL_IMPORT_ROOTS, (module, dependency)
        active.remove(module)
        imports[module] = dependencies

    for module in MODEL_ROOTS:
        visit(module)
    return imports


def compile_in_import_order(imports: dict[str, set[str]], compile_module: Callable[[str], None]) -> None:
    """Compile each module once all of its imports are compiled, up to `COMPILE_WORKERS` at a time.

    Modules that do not depend on each other compile at the same time. When the scheduler sees a
    failure, it submits no further modules, waits for the submitted ones and raises the failure.
    """
    waiting = dict(imports)  # `imports` lists each module after all of its imports.
    done: set[str] = set()
    with ThreadPoolExecutor(max_workers=COMPILE_WORKERS) as pool:
        running: dict[Future[None], str] = {}
        while waiting or running:
            for module in [module for module, needed in waiting.items() if needed <= done]:
                del waiting[module]
                running[pool.submit(compile_module, module)] = module
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                done.add(running.pop(future))


@pytest.fixture(scope="module")
def isolated_model(tmp_path_factory: pytest.TempPathFactory,
                   lean_sysroot: Path) -> Path:
    """Compile copied model sources with only their own artifacts and the pinned sysroot."""
    directory = tmp_path_factory.mktemp("model-ownership") / "model"
    directory.mkdir()
    environment = {**os.environ, "LEAN_PATH": str(directory), "LEAN_SRC_PATH": str(directory)}
    imports = model_closure()
    for module in imports:
        relative = Path(module.replace(".", "/") + ".lean")
        (directory / relative).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(module_source(module), directory / relative)

    def compile_module(module: str) -> None:
        """Compile one copied module against the artifacts of its imports."""
        source = directory / (module.replace(".", "/") + ".lean")
        result = run_command([str(lean_sysroot / "bin/lean"), "-R", str(directory), "-o", str(source.with_suffix(".olean")),
                              str(source)], cwd=directory, environment=environment,
                             timeout=MODULE_TIMEOUT_SECONDS)
        assert result.returncode == 0, result.diagnostic()

    compile_in_import_order(imports, compile_module)
    return directory


def test_independent_modules_compile_at_the_same_time() -> None:
    """`compile_in_import_order` overlaps independent modules and starts a module after its imports.

    Both leaves wait at one barrier, so the test fails with a barrier timeout if they run one after
    the other; the consumer must see both leaves finished.
    """
    leaves = threading.Barrier(2, timeout=10)
    finished: list[str] = []

    def compile_module(module: str) -> None:
        """Record the order; the leaves wait for each other."""
        if module != "consumer":
            leaves.wait()
        else:
            assert sorted(finished) == ["left", "right"], finished
        finished.append(module)

    compile_in_import_order({"left": set(), "right": set(), "consumer": {"left", "right"}}, compile_module)
    assert finished[-1] == "consumer"


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_source_imports_parses_module_modifiers() -> None:
    """`source_imports` keeps module names and ignores trailing Lake shake annotations."""
    header = (
        "module\n"
        "public import Belay.Sqlite.Model.A\n"
        "public meta import all Belay.Sqlite.Model.B -- shake: keep\n"
        "import all Belay.Sqlite.Model.C\n"
        "meta import Init.Data.List.Basic\n"
    )
    assert source_imports(header) == [
        "Belay.Sqlite.Model.A",
        "Belay.Sqlite.Model.B",
        "Belay.Sqlite.Model.C",
        "Init.Data.List.Basic",
    ]


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
def test_neutral_consumer_uses_structural_facts(isolated_model: Path,
                                              lean_sysroot: Path) -> None:
    """Lookup, updates, projections and conformance laws remain usable without a logical contract."""
    source = isolated_model / "Consumer.lean"
    source.write_text("\n".join(f"import {module}" for module in MODEL_ROOTS) + "\n" +
        "#check Belay.ND.Certain\n#check Belay.Sqlite.Model.Conforms.setRows\n#check Belay.Sqlite.Model.Database.setRows_comm\n"
        "#check Belay.Sqlite.Model.TableExtends.project\n#check Belay.Sqlite.Model.Database.table_addColumn\n"
        "#check Belay.Sqlite.Model.Table.project_newColumn\n"
        "#check Belay.Sqlite.Model.Conformance.statement_atomicity\n")
    result = run_command([str(lean_sysroot / "bin/lean"), "-R", str(isolated_model), str(source)], cwd=isolated_model,
        environment={**os.environ, "LEAN_PATH": str(isolated_model), "LEAN_SRC_PATH": str(isolated_model)},
        timeout=15)
    assert result.returncode == 0, result.diagnostic()
