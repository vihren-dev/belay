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


def header_tokens(source: str) -> list[str]:
    """The tokens of a Lean source in order, without comments: `--` comments to the end of the
    line and nested `/-` `-/` comments. A name with `«»` parts is one token, with the guillemets
    removed. A token is a maximal run of characters that is not whitespace."""
    tokens: list[str] = []
    current = ""
    index = 0
    while index < len(source):
        comment = source.startswith("--", index) or source.startswith("/-", index)
        if comment or source[index].isspace():
            if current:
                tokens.append(current)
                current = ""
            if source.startswith("--", index):
                end = source.find("\n", index)
                index = len(source) if end < 0 else end
            elif source.startswith("/-", index):
                depth, index = 1, index + 2
                while index < len(source) and depth > 0:
                    if source.startswith("/-", index):
                        depth, index = depth + 1, index + 2
                    elif source.startswith("-/", index):
                        depth, index = depth - 1, index + 2
                    else:
                        index += 1
            else:
                index += 1
        elif source[index] == "«":
            end = source.find("»", index)
            end = len(source) if end < 0 else end
            current += source[index + 1:end]
            index = end + 1
        else:
            current += source[index]
            index += 1
    return tokens + ([current] if current else [])


def imported_modules(source: str) -> list[str]:
    """The modules that the header of a Lean source imports: after an optional `module`, each
    command `[public] [meta] import [all] Name`, with any whitespace, line breaks and comments
    between the words. The header ends at the first other token."""
    tokens = header_tokens(source)
    index = 1 if tokens[:1] == ["module"] else 0
    modules: list[str] = []
    while True:
        for keyword in ("public", "meta"):
            if tokens[index:index + 1] == [keyword]:
                index += 1
        if tokens[index:index + 1] != ["import"]:
            return modules
        index += 1
        if tokens[index:index + 1] == ["all"]:
            index += 1
        if index >= len(tokens):
            return modules
        modules.append(tokens[index])
        index += 1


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
    """`imported_modules` reads each import command of the header, with whitespace, line breaks or
    comments between the words, several commands on one line, a modifier, and a name with `«»`
    parts, so such a command cannot hide a finder import from the check. It does not read an
    import in a comment or after the header."""
    source = ("module\n  import\tA.B\nimport\n  C -- /- import X\npublic import D\n"
              "import all E import «F».G\n/- /- nested -/ import Y -/ meta import H\n"
              "-- import Z\nset_option doc.verso true\nimport W\n")
    assert imported_modules(source) == ["A.B", "C", "D", "E", "F.G", "H"]
    finder = FINDERS + ".BlockFinder"
    law = "Belay.Sqlite.Model.Queries.Steps.BlockLaws"
    hidden = f"import Init -- /-\nimport «Belay».{finder.removeprefix('Belay.')}\n/- end -/\n"
    assert finder_import_problems({law: imported_modules(hidden)}) == [f"{law} imports {finder}"]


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
