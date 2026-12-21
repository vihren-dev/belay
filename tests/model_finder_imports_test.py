"""No file of laws of the model imports a finder, and the root module of the model gives no finder.

The finders of the model have no law, and no theorem may read them: the Level 1 check checks each
certificate that they propose (ADR 0035, D7, D8). They are the files of the directory
`Belay/Sqlite/Model/Queries/Steps/Finders`, the files of `Belay/Sqlite/Model/Certificates` whose
names begin with `Finder`, and their root `Belay.Sqlite.Model.Finders`, which a user imports to
search. A finder or an example file may reach a finder through its imports; each other file of
the model has no import path to a finder, also through an example file. The root module
`Belay.Sqlite.Model` has no exemption, so `import Belay.Sqlite.Model` gives no finder. The kernel
test asks the pinned compiler for the imports of all source files of the built model package in
one call (`lean --deps-json`), so it sees each import as Lean reads the
header. The unit test checks the rule on a map of imports. `tests/test_model_package.py` checks
the same rule for the Lean files of the other packages.
"""

from collections.abc import Mapping, Sequence
import json
from pathlib import Path

import pytest

from tests.runtime_fixtures import require_file
from tests.runtime_support import run_command

FINDER_ROOT = "Belay.Sqlite.Model.Finders"
"""The root module of the finders, which imports each finder of the model."""
STEP_FINDERS = "Belay.Sqlite.Model.Queries.Steps.Finders"
"""The module prefix of the decoders and the finders of the query steps."""
CERTIFICATES = "Belay.Sqlite.Model.Certificates"
"""The module prefix of the certificate module, whose finders have names that begin with
`Finder`."""
DEPS_DEADLINE_SECONDS = 60
"""The deadline of the one `lean --deps-json` call, which reads only the headers."""


def is_example_module(module: str) -> bool:
    """Whether the module is a compiled example or an example helper, as the model package test
    (`tests/test_model_package.py`) names them."""
    name = module.rsplit(".", 1)[-1]
    return name.endswith("Examples") or name == "ExampleSupport"


def is_finder_module(module: str) -> bool:
    """Whether the module is a finder: `FINDER_ROOT`, a module below `STEP_FINDERS`, or a module
    below `CERTIFICATES`, also in a subdirectory, whose last name part begins with `Finder`."""
    return (module == FINDER_ROOT or module.startswith(STEP_FINDERS + ".")
            or (module.startswith(CERTIFICATES + ".") and module.rsplit(".", 1)[-1].startswith("Finder")))


def finder_import_problems(imports: Mapping[str, Sequence[str]]) -> list[str]:
    """Each import of a module that reaches a finder (`is_finder_module`) by a module that is not a
    finder and not an example module, as `importer imports imported`. A module reaches a finder
    when it is a finder or imports a module that reaches one, also through an example module.
    `imports` maps each module to the modules that its header imports."""
    reaching = {module for module in imports if is_finder_module(module)}
    reaching |= {name for names in imports.values() for name in names if is_finder_module(name)}
    grown = True
    while grown:
        added = {module for module, names in imports.items()
                 if module not in reaching and any(name in reaching for name in names)}
        reaching |= added
        grown = bool(added)
    return [f"{module} imports {imported}" for module, names in sorted(imports.items())
            if not is_finder_module(module) and not is_example_module(module)
            for imported in names if imported in reaching]


def header_imports(path: Path, record: object, *, exported_only: bool = False) -> list[str]:
    """Read each dependency from a successful compiler header. With `exported_only`, include
    public edges of a module file and all edges of a plain file."""
    assert isinstance(record, dict) and record.get("errors") == [], f"{path}: {record}"
    result = record.get("result")
    entries = result.get("imports") if isinstance(result, dict) else None
    assert isinstance(result, dict) and isinstance(result.get("isModule"), bool), f"{path}: {record}"
    assert isinstance(entries, list), f"{path}: {record}"
    modules: list[str] = []
    for entry in entries:
        module = entry.get("module") if isinstance(entry, dict) else None
        assert isinstance(module, str), f"{path}: {entry}"
        assert isinstance(entry.get("isExported"), bool), f"{path}: {entry}"
        if not exported_only or not result["isModule"] or entry["isExported"]:
            modules.append(module)
    return modules


def compiler_imports(package: Path, files: Sequence[Path], lean_sysroot: Path, *,
                     exported_only: bool = False) -> dict[str, list[str]]:
    """The modules that the header of each file of `files`, Lean files of the package directory
    `package`, imports, by the module name of the file in the package, as the pinned compiler reads
    the headers (`lean --deps-json`, one result for each file in the order of the files). A header
    that the compiler cannot read fails the test. With `exported_only`, follow only public imports."""
    result = run_command([str(lean_sysroot / "bin/lean"), "--deps-json", *map(str, files)],
                         cwd=package, timeout=DEPS_DEADLINE_SECONDS)
    assert result.returncode == 0, result.diagnostic()
    decoded: object = json.loads(result.stdout)
    headers = decoded.get("imports") if isinstance(decoded, dict) else None
    assert isinstance(headers, list) and len(headers) == len(files), (
        f"no one result for each of {len(files)} files: {result.stdout[:200]}")
    return {".".join(path.relative_to(package).with_suffix("").parts): header_imports(path, header, exported_only=exported_only)
            for path, header in zip(files, headers, strict=True)}


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_problems_name_a_finder_import_of_a_file_of_laws() -> None:
    """`finder_import_problems` names the import of a finder of each kind by a file of laws and by
    the root module, and the import of an example file that imports a finder, and accepts the
    imports of a finder by a finder, the finder root and an example file."""
    step_finder = STEP_FINDERS + ".BlockFinder"
    certificate_finder = CERTIFICATES + ".Sub.FinderParts"
    imports = {
        "Belay.Sqlite.Model.Queries.Steps.BlockLaws": [step_finder, "Belay.Sqlite.Model.Bags.Bag"],
        CERTIFICATES + ".Check": [certificate_finder, CERTIFICATES + ".Step"],
        "Belay.Sqlite.Model": [FINDER_ROOT],
        CERTIFICATES + ".FinderCombinators": [CERTIFICATES + ".Finder"],
        STEP_FINDERS + ".Other": [step_finder],
        FINDER_ROOT: [step_finder, certificate_finder],
        "Belay.Sqlite.Model.Queries.Steps.BlockCheckExamples": [step_finder],
        "Belay.Sqlite.Model.Queries.Steps.BlockMeaning": ["Belay.Sqlite.Model.Queries.Steps.BlockCheckExamples"],
    }
    assert finder_import_problems(imports) == [
        f"Belay.Sqlite.Model imports {FINDER_ROOT}",
        f"{CERTIFICATES}.Check imports {certificate_finder}",
        f"Belay.Sqlite.Model.Queries.Steps.BlockLaws imports {step_finder}",
        "Belay.Sqlite.Model.Queries.Steps.BlockMeaning imports Belay.Sqlite.Model.Queries.Steps.BlockCheckExamples"]


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(90)
def test_no_file_of_laws_imports_a_finder(runtime_root: Path, lean_sysroot: Path) -> None:
    """No source file of the built model package that is not a finder or an example file, also the
    root module, imports a finder (`finder_import_problems` over `compiler_imports`). The built
    package has the compiled root module and the compiled finder root, and keeps its sources."""
    package = runtime_root / "packages/belay-sqlite-model"
    library = package / ".lake/build/lib/lean"
    require_file(library / "Belay/Sqlite/Model.olean")
    require_file(library / "Belay/Sqlite/Model/Finders.olean")
    imports = compiler_imports(package, sorted((package / "Belay").rglob("*.lean")), lean_sysroot)
    expected = {STEP_FINDERS + ".BlockFinder", CERTIFICATES + ".FinderProposals", FINDER_ROOT}
    assert expected <= set(imports), (
        f"the finders are missing in {package}; check that the runtime root contains the built "
        "model package with its sources (`--runtime-root`)")
    problems = finder_import_problems(imports)
    assert problems == [], f"files of laws import finders: {problems}"


@pytest.mark.unit
@pytest.mark.timeout(10)
@pytest.mark.parametrize("is_module", [False, True])
def test_exported_header_imports(is_module: bool) -> None:
    """The compiler header reader follows private edges only for full closures or plain files."""
    header = {"errors": [], "result": {"isModule": is_module, "imports": [
        {"module": "Shared", "isExported": True}, {"module": "Helper", "isExported": False}]}}
    path = Path("Consumer.lean")
    assert header_imports(path, header) == ["Shared", "Helper"]
    assert header_imports(path, header, exported_only=True) == (["Shared"] if is_module else ["Shared", "Helper"])
