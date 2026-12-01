"""No file of laws of the model imports a finder of the query steps.

The directory `Belay/Sqlite/Model/Queries/Steps/Finders` of the model package holds the decoders and
the finders of the query steps (ADR 0035, D7, D8). They have no law, and no theorem may read them:
the Level 1 check checks each certificate that they propose. So a file outside this directory may
import a file of it only when the file is an example file, or the root module, which gives each
module of the model to `import Belay.Sqlite.Model`. The kernel test asks the pinned compiler for
the imports of all source files in one call (`lean --deps-json`), so it sees each import as Lean
reads the header. The unit test checks the rule on a map of imports.
"""

from collections.abc import Mapping, Sequence
import json
from pathlib import Path

import pytest

from tests.runtime_support import run_command

PACKAGE = Path("packages/belay-sqlite-model")
"""The model package below the runtime root."""
ROOT_MODULE = "Belay.Sqlite.Model"
"""The root module of the model, which imports each module of the model's core."""
FINDERS = "Belay.Sqlite.Model.Queries.Steps.Finders"
"""The module prefix of the files of the decoders and the finders of the query steps."""
DEPS_DEADLINE_SECONDS = 60
"""The deadline of the one `lean --deps-json` call, which reads only the headers."""


def is_example_module(module: str) -> bool:
    """Whether the module is a compiled example or an example helper, as the model package test
    (`tests/test_model_package.py`) names them."""
    name = module.rsplit(".", 1)[-1]
    return name.endswith("Examples") or name == "ExampleSupport"


def finder_import_problems(imports: Mapping[str, Sequence[str]]) -> list[str]:
    """Each import of a module below `FINDERS` by a module that is not below `FINDERS`, not an
    example module and not `ROOT_MODULE`, as `importer imports imported`. `imports` maps each
    module to the modules that its header imports."""
    return [f"{module} imports {imported}" for module, names in sorted(imports.items())
            if not module.startswith(FINDERS + ".") and module != ROOT_MODULE
            and not is_example_module(module)
            for imported in names if imported.startswith(FINDERS + ".")]


def compiler_imports(package: Path, lean_sysroot: Path) -> dict[str, list[str]]:
    """The modules that the header of each source file of the model package imports, as the pinned
    compiler reads the headers (`lean --deps-json`, one result for each file in the order of the
    files). A header that the compiler cannot read fails the test."""
    files = sorted((package / "Belay").rglob("*.lean"))
    result = run_command([str(lean_sysroot / "bin/lean"), "--deps-json", *map(str, files)],
                         cwd=package, timeout=DEPS_DEADLINE_SECONDS)
    assert result.returncode == 0, result.diagnostic()
    headers = json.loads(result.stdout)["imports"]
    assert len(headers) == len(files), f"{len(headers)} results for {len(files)} files"
    imports: dict[str, list[str]] = {}
    for path, header in zip(files, headers, strict=True):
        assert header["errors"] == [], f"{path}: {header['errors']}"
        module = ".".join(path.relative_to(package).with_suffix("").parts)
        imports[module] = [entry["module"] for entry in header["result"]["imports"]]
    return imports


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_problems_name_a_finder_import_of_a_file_of_laws() -> None:
    """`finder_import_problems` names the import of a finder by a file of laws, and accepts the
    imports of a finder by a finder, an example file and the root module."""
    finder = FINDERS + ".BlockFinder"
    imports = {
        "Belay.Sqlite.Model.Queries.Steps.BlockLaws": [finder, "Belay.Sqlite.Model.Bags.Bag"],
        FINDERS + ".Other": [finder],
        "Belay.Sqlite.Model.Queries.Steps.BlockCheckExamples": [finder],
        ROOT_MODULE: [finder],
    }
    assert finder_import_problems(imports) == [
        f"Belay.Sqlite.Model.Queries.Steps.BlockLaws imports {finder}"]


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(90)
def test_no_file_of_laws_imports_a_finder(runtime_root: Path, lean_sysroot: Path) -> None:
    """No source file of the model package outside the finders, the example files and the root
    module imports a file of the finders of the query steps (`finder_import_problems` over
    `compiler_imports`)."""
    imports = compiler_imports(runtime_root / PACKAGE, lean_sysroot)
    assert any(module.startswith(FINDERS + ".") for module in imports), (
        f"no module below {FINDERS}; check that the runtime root contains the sources of "
        f"{PACKAGE} (`--runtime-root`)")
    problems = finder_import_problems(imports)
    assert problems == [], f"files of laws import finders: {problems}"
