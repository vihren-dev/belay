"""Check the model import boundaries for the core, finders and other packages."""

from pathlib import Path
import re
import tomllib

import pytest

from tests.test_concept_dag import DOMAIN, PUBLIC_CORE, imports
from tests.model_finder_imports_test import FINDER_ROOT, compiler_imports, finder_import_problems, is_finder_module

from tools.sync_model_lakefile import model_globs, package_modules

ROOT: Path = Path(__file__).resolve().parents[1]
"""The repository root."""
PACKAGE: Path = ROOT / "packages/belay-sqlite-model"
"""The Lean model package directory."""
ROOT_MODULE: str = "Belay.Sqlite.Model"
"""The public module that imports the core."""
EXEC_ROOT: str = "Belay.Sqlite.Model.Exec"
"""The public module for executable model operations."""
MODEL_ROOTS: set[str] = {ROOT_MODULE, EXEC_ROOT, "Belay.Sqlite.Model.Finders"}
"""The three public roots of the model library (the codec has its own library)."""
CORE_LIBRARY: str = "Belay.Sqlite.Model"
"""The Lake library of `lakefile.toml` whose modules, except the examples and the finders, form the
core."""
CODEC_LIBRARY: str = "Belay.Sqlite.Model.Codec"
"""The Lake library of `lakefile.toml` that contains the transport codecs and error messages."""
ALLOWED_EXTERNAL_IMPORT_ROOTS: set[str] = {"Init"}
"""Allow Init and its children. The named exceptions below apply to exact module names."""
ALLOWED_EXTERNAL_IMPORT_MODULES: set[str] = {"Lean.Meta.Tactic.Simp.RegisterCommand", *PUBLIC_CORE}
"""Public shared facades and the `register_simp_attr` command for name-trace proofs (ADR 0006)."""


def module_path(module: str) -> Path:
    """The source file of a model module."""
    return PACKAGE / (module.replace(".", "/") + ".lean")


def lake_glob_modules(pattern: str, modules: set[str]) -> set[str]:
    """The modules that a Lake glob selects: `X` is X, `X.*` is X and its submodules, `X.+` its submodules."""
    if pattern.endswith((".*", ".+")):
        prefix = pattern[:-2]
        below = {module for module in modules if module.startswith(prefix + ".")}
        return below | ({prefix} & modules if pattern.endswith(".*") else set())
    assert pattern in modules, f"lakefile.toml names {pattern}, which has no source file"
    return {pattern}


def is_example_module(module: str) -> bool:
    """Compiled examples and their helpers: Lake builds and checks them, and the root does not import them."""
    name = module.rsplit(".", 1)[-1]
    return name.endswith("Examples") or name == "ExampleSupport"


def codec_root_modules() -> set[str]:
    """The roots of the codec library in `lakefile.toml`."""
    configuration = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    return set(next(entry for entry in configuration["lean_lib"] if entry["name"] == CODEC_LIBRARY)["roots"])


def library_modules() -> set[str]:
    """The modules of the core library in `lakefile.toml`, without the examples: the core and the
    finders (`is_finder_module`)."""
    configuration = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    library = next(entry for entry in configuration["lean_lib"] if entry["name"] == CORE_LIBRARY)
    modules = package_modules(PACKAGE)
    selected: set[str] = set()
    for pattern in library["roots"] + library["globs"]:
        selected |= lake_glob_modules(pattern, modules)
    return {module for module in selected if not is_example_module(module)}


IMPORT_LINE_PATTERN: re.Pattern[str] = re.compile(r"(?m)^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?(.+)$")
"""Match plain and Lean `module` import statements, capturing the imported module list."""


def source_imports(text: str) -> list[str]:
    """Return every module name imported in `text`, including `public`, `meta`, and `all` forms."""
    return [dependency for line in IMPORT_LINE_PATTERN.findall(text) for dependency in line.partition("--")[0].split()]


def root_import_closure(root: str = ROOT_MODULE) -> tuple[set[str], list[tuple[str, str]]]:
    """The model modules that the module `root` reaches through imports, and each import from
    outside the model."""
    pending = [root]
    reached: set[str] = set()
    external: list[tuple[str, str]] = []
    while pending:
        module = pending.pop()
        if module in reached:
            continue
        reached.add(module)
        for dependency in source_imports(module_path(module).read_text()):
            if dependency == ROOT_MODULE or dependency.startswith(ROOT_MODULE + "."):
                pending.append(dependency)
            else:
                external.append((module, dependency))
    return reached, external


def allowed_dependency(module: str) -> bool:
    """Keep the domain's optional transport out of the model core and finder libraries."""
    if module == DOMAIN + ".Codec" or module.startswith(DOMAIN + ".Codec."):
        return False
    return module.partition(".")[0] in {*ALLOWED_EXTERNAL_IMPORT_ROOTS, DOMAIN} or module in ALLOWED_EXTERNAL_IMPORT_MODULES


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_source_imports_parses_module_modifiers() -> None:
    """`source_imports` keeps module names and ignores trailing Lake shake annotations."""
    header = (
        "module\n"
        "public import Belay.Sqlite.Model.A\n"
        "public meta import all Belay.Sqlite.Model.B -- shake: keep\n"
        "import all Belay.Sqlite.Model.C\n"
    )
    assert source_imports(header) == [
        "Belay.Sqlite.Model.A",
        "Belay.Sqlite.Model.B",
        "Belay.Sqlite.Model.C",
    ]


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_model_globs_match_sorted_sources() -> None:
    """Check that the model manifest lists each source file that the sync tool selects, in order."""
    configuration = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    model = next(entry for entry in configuration["lean_lib"] if entry["name"] == CORE_LIBRARY)
    assert model["globs"] == model_globs(PACKAGE, codec_root_modules())


@pytest.mark.unit
def test_model_libraries_have_exact_public_roots() -> None:
    """The model exposes three roots and the separate codec library exposes the fourth."""
    configuration = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    model = next(entry for entry in configuration["lean_lib"] if entry["name"] == CORE_LIBRARY)
    codec = next(entry for entry in configuration["lean_lib"] if entry["name"] == CODEC_LIBRARY)
    assert set(model["roots"]) == MODEL_ROOTS
    assert len(model["roots"]) == len(MODEL_ROOTS)
    assert codec["roots"] == [CODEC_LIBRARY]


@pytest.mark.unit
def test_root_imports_only_its_library_and_dependencies() -> None:
    """`import Belay.Sqlite.Model` gives every model core module and the domain's concept facades.

    The import closure excludes examples, finders and the codec. External imports must belong to
    the domain, Lean's prelude or the named dependencies allowed by `allowed_dependency`.
    """
    reached, external = root_import_closure()
    unexpected = [(module, dependency) for module, dependency in external if not allowed_dependency(dependency)]
    assert not unexpected, f"model modules import unexpected dependencies: {unexpected}"
    domain_facades = {DOMAIN + "." + concept for concept in ("Values", "Forms", "Catalog", "Expressions", "Resolution")}
    assert domain_facades <= {dependency for dependency, public, _ in imports(module_path(ROOT_MODULE).read_text()) if public}
    examples = sorted(module for module in reached if is_example_module(module))
    assert not examples, f"the root imports compiled examples: {examples}"
    codec = sorted(name for name in reached if name == CODEC_LIBRARY or name.startswith(CODEC_LIBRARY + "."))
    assert not codec, f"the root imports the codec: {codec}"
    core = {module for module in library_modules() if not is_finder_module(module)}
    assert not reached - core, f"the root imports modules outside the core library: {sorted(reached - core)}"
    assert not core - reached, (f"core modules that `import Belay.Sqlite.Model` does not give; "
                                f"import them in Belay/Sqlite/Model.lean: {sorted(core - reached)}")


@pytest.mark.unit
def test_finder_root_gives_each_finder_and_only_core_modules() -> None:
    """`import Belay.Sqlite.Model.Finders` gives each finder of the core library in `lakefile.toml`
    (`is_finder_module`), besides them only core modules, and outside the model only what the root
    may import, including modules of the domain. It is a root of the core library, so other packages can import it."""
    reached, external = root_import_closure(FINDER_ROOT)
    assert [dependency for _, dependency in external if not allowed_dependency(dependency)] == []
    configuration = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    assert FINDER_ROOT in next(entry for entry in configuration["lean_lib"] if entry["name"] == CORE_LIBRARY)["roots"]
    finders = {module for module in library_modules() if is_finder_module(module)}
    assert not finders - reached, f"finders that {FINDER_ROOT} does not give: {sorted(finders - reached)}"
    assert not reached - library_modules(), f"{FINDER_ROOT} imports examples or codec modules: {sorted(reached - library_modules())}"


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_no_file_of_laws_of_another_package_imports_a_finder(lean_sysroot: Path) -> None:
    """The test reads the headers of the Lean files of each package of `packages/` outside its
    `.lake` folder, also each `lakefile.lean`, with the pinned compiler. Only a finder or an example module reaches a finder
    of the model, also the finder root, through its imports (`finder_import_problems`). The import test of the finders
    (`tests/model_finder_imports_test.py`) checks the built model package in its Nix suite."""
    imports: dict[str, list[str]] = {}
    for package in sorted(path for path in (ROOT / "packages").iterdir() if path.is_dir()):
        files = sorted(path for path in package.rglob("*.lean") if ".lake" not in path.relative_to(package).parts)
        found = compiler_imports(package, files, lean_sysroot)
        imports |= {(f"{package.name}/lakefile" if module == "lakefile" else module): names
                    for module, names in found.items()}
    assert {"Belay", FINDER_ROOT, "belay/lakefile"} <= set(imports)
    assert finder_import_problems(imports) == []
