"""No file of laws of the model imports a finder of the query steps.

The directory `Belay/Sqlite/Model/Queries/Steps/Finders` of the model package holds the decoders and
the finders of the query steps (ADR 0035, D7, D8). They have no law, and no theorem may read them:
the Level 1 check checks each certificate that they propose. So a file outside this directory may
import a file of it only when the file is an example file, or the root module, which gives each
module of the model to `import Belay.Sqlite.Model`. The test reads the `import` lines of the
sources, so it runs with the source checks of each pull request.
"""

from collections.abc import Mapping
from pathlib import Path
import re

import pytest

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "packages/belay-sqlite-model"
ROOT_MODULE = "Belay.Sqlite.Model"
"""The root module of the model, which imports each module of the model's core."""
FINDERS = "Belay.Sqlite.Model.Queries.Steps.Finders"
"""The module prefix of the files of the decoders and the finders of the query steps."""


def is_example_module(module: str) -> bool:
    """Whether the module is a compiled example or an example helper, as the model package test
    (`tests/test_model_package.py`) names them."""
    name = module.rsplit(".", 1)[-1]
    return name.endswith("Examples") or name == "ExampleSupport"


def finder_import_problems(imports: Mapping[str, list[str]]) -> list[str]:
    """Each import of a module below `FINDERS` by a module that is not below `FINDERS`, not an
    example module and not `ROOT_MODULE`, as `importer imports imported`. `imports` maps each
    module to the modules that its `import` lines name."""
    return [f"{module} imports {imported}" for module, names in sorted(imports.items())
            if not module.startswith(FINDERS + ".") and module != ROOT_MODULE
            and not is_example_module(module)
            for imported in names if imported.startswith(FINDERS + ".")]


def source_imports() -> dict[str, list[str]]:
    """The modules that the `import` lines of each source file of the model package name."""
    imports: dict[str, list[str]] = {}
    for path in (PACKAGE / "Belay").rglob("*.lean"):
        module = ".".join(path.relative_to(PACKAGE).with_suffix("").parts)
        imports[module] = imported_modules(path.read_text(encoding="utf-8"))
    return imports


def imported_modules(source: str) -> list[str]:
    """The modules that the `import` commands of a Lean source name. Comments are removed first,
    and the keywords `public`, `meta`, `import` and `all` and the module name may be separated
    by any whitespace, line breaks included."""
    code = re.sub(r"/-.*?-/", " ", source, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", " ", code)
    return re.findall(
        r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.]*)", code)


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


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_imported_modules_reads_indented_imports() -> None:
    """`imported_modules` reads an import command with whitespace or a line break before or after
    the keyword, and with a modifier, so such a command cannot hide a finder import from the
    check; it does not read an import in a comment."""
    source = ("  import\tA.B\nimport\n  C\npublic import D\nimport all E\n"
              "-- import F\n/- import G -/\nimportant H\n")
    assert imported_modules(source) == ["A.B", "C", "D", "E"]
    finder = FINDERS + ".BlockFinder"
    law = "Belay.Sqlite.Model.Queries.Steps.BlockLaws"
    assert finder_import_problems({law: imported_modules(f"import\n  {finder}\n")}) == [
        f"{law} imports {finder}"]


@pytest.mark.unit
@pytest.mark.timeout(30)
def test_no_file_of_laws_imports_a_finder() -> None:
    """No source file of the model package outside the finders, the example files and the root
    module imports a file of the finders of the query steps."""
    imports = source_imports()
    assert any(module.startswith(FINDERS + ".") for module in imports), (
        f"no module below {FINDERS}; check the path {PACKAGE}")
    problems = finder_import_problems(imports)
    assert problems == [], f"files of laws import finders: {problems}"
