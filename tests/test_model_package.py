"""The standalone model and codec build independently, and the core imports only Lean's prelude and one Lean module."""

import os
from pathlib import Path
import re
import tomllib

import pytest

from tests.model_finder_imports_test import FINDER_ROOT, is_finder_module
from tests.runtime_support import run_command

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "packages/belay-sqlite-model"
ROOT_MODULE = "Belay.Sqlite.Model"
CORE_LIBRARY = "Belay.Sqlite.Model"
"""The Lake library of `lakefile.toml` whose modules, except the examples and the finders, form the
core."""
CODEC_LIBRARY = "Belay.Sqlite.Model.Codec"
"""The Lake library of `lakefile.toml` whose roots are the codec modules, in the directories of their divisions."""
ALLOWED_EXTERNAL_IMPORT_ROOTS = {"Init"}
"""The core uses only Lean's prelude; `Std` and the Lean compiler API add import cost it does not need."""
ALLOWED_EXTERNAL_IMPORT_MODULES = {"Lean.Meta.Tactic.Simp.RegisterCommand"}
"""The one module outside the prelude that the core may import (ADR 0006, amendment of 2026-10-26): it gives
`register_simp_attr`, for the named simp sets of the name-trace proofs. Any other `Lean` or `Std` import fails."""


def module_path(module: str) -> Path:
    """The source file of a model module."""
    return PACKAGE / (module.replace(".", "/") + ".lean")


def all_package_modules() -> set[str]:
    """Every module that has a source file in the model package."""
    return {".".join(path.relative_to(PACKAGE).with_suffix("").parts)
            for path in (PACKAGE / "Belay").rglob("*.lean")}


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
    modules = all_package_modules()
    selected: set[str] = set()
    for pattern in library["roots"] + library["globs"]:
        selected |= lake_glob_modules(pattern, modules)
    return {module for module in selected if not is_example_module(module)}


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
        for line in re.findall(r"(?m)^import (.+)$", module_path(module).read_text()):
            for dependency in line.split():
                if dependency == ROOT_MODULE or dependency.startswith(ROOT_MODULE + "."):
                    pending.append(dependency)
                else:
                    external.append((module, dependency))
    return reached, external


@pytest.mark.unit
def test_root_imports_the_core_and_only_the_prelude() -> None:
    """The model's boundary (ADR 0006): `import Belay.Sqlite.Model` gives every core module, and only them.

    Each module of the core library in `lakefile.toml`, except the compiled examples and the
    finders (`is_finder_module`), is reached from the root, also through the sub-roots that the root
    imports. The root reaches no example, no finder and no codec module, and no module outside the
    model except Lean's prelude (`Init`) and the modules of `ALLOWED_EXTERNAL_IMPORT_MODULES`. The test reads the sources only, so it runs with the
    source checks of each pull request.
    """
    reached, external = root_import_closure()
    outside_prelude = [(module, dependency) for module, dependency in external
                       if dependency.split(".")[0] not in ALLOWED_EXTERNAL_IMPORT_ROOTS
                       and dependency not in ALLOWED_EXTERNAL_IMPORT_MODULES]
    assert not outside_prelude, f"core modules import more than Lean's prelude: {outside_prelude}"
    examples = sorted(module for module in reached if is_example_module(module))
    assert not examples, f"the root imports compiled examples: {examples}"
    codec = sorted(reached & codec_root_modules())
    assert not codec, f"the root imports the codec: {codec}"
    core = {module for module in library_modules() if not is_finder_module(module)}
    assert not reached - core, f"the root imports modules outside the core library: {sorted(reached - core)}"
    assert not core - reached, (f"core modules that `import Belay.Sqlite.Model` does not give; "
                                f"import them in Belay/Sqlite/Model.lean: {sorted(core - reached)}")


@pytest.mark.unit
def test_finder_root_gives_each_finder_and_only_core_modules() -> None:
    """`import Belay.Sqlite.Model.Finders` gives each finder of the core library in `lakefile.toml`
    (`is_finder_module`), besides them only core modules, and outside the model only what the root
    may import. It is a root of the core library, so other packages can import it."""
    reached, external = root_import_closure(FINDER_ROOT)
    assert [dependency for _, dependency in external if dependency.split(".")[0] not in ALLOWED_EXTERNAL_IMPORT_ROOTS
            and dependency not in ALLOWED_EXTERNAL_IMPORT_MODULES] == []
    configuration = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    assert FINDER_ROOT in next(entry for entry in configuration["lean_lib"] if entry["name"] == CORE_LIBRARY)["roots"]
    finders = {module for module in library_modules() if is_finder_module(module)}
    assert not finders - reached, f"finders that {FINDER_ROOT} does not give: {sorted(finders - reached)}"
    assert not reached - library_modules(), f"{FINDER_ROOT} imports examples or codec modules: {sorted(reached - library_modules())}"


def outside_finder_imports(lean_imports: dict[str, list[str]]) -> list[str]:
    """Each import of a finder of the model (`is_finder_module`) by a Lean file of another package
    that is not an example file, as `file imports module`. `lean_imports` maps each file to the
    modules of its `import` lines."""
    return [f"{path} imports {module}" for path, modules in sorted(lean_imports.items())
            if not is_example_module(Path(path).stem) for module in modules if is_finder_module(module)]


@pytest.mark.unit
def test_outside_finder_imports_name_each_import_of_a_finder_by_a_file_of_laws() -> None:
    """`outside_finder_imports` names the imports of the finder root and of a finder module by a
    file that is not an example file, and accepts an example file and the model root."""
    found = outside_finder_imports({
        "packages/belay/Belay/Sqlite/Laws.lean": [FINDER_ROOT, ROOT_MODULE],
        "packages/belay/Belay/Sqlite/Search.lean": [ROOT_MODULE + ".Certificates.Finder"],
        "packages/belay/Belay/Sqlite/SearchExamples.lean": [FINDER_ROOT]})
    assert found == [f"packages/belay/Belay/Sqlite/Laws.lean imports {FINDER_ROOT}",
                     f"packages/belay/Belay/Sqlite/Search.lean imports {ROOT_MODULE}.Certificates.Finder"]


@pytest.mark.unit
def test_no_file_of_laws_of_another_package_imports_a_finder() -> None:
    """No Lean file of a package of `packages/` other than the model, except an example file,
    imports a finder of the model, also not the finder root. The import test of the finders
    (`tests/model_finder_imports_test.py`) checks the files of the model."""
    lean_imports = {str(path.relative_to(ROOT)): " ".join(re.findall(r"(?m)^import (.+)$", path.read_text())).split()
                    for package in (ROOT / "packages").iterdir() if package.is_dir() and package != PACKAGE
                    for path in package.rglob("*.lean") if ".lake" not in path.relative_to(package).parts}
    assert any(path.startswith("packages/belay/") for path in lean_imports)
    assert outside_finder_imports(lean_imports) == []


@pytest.fixture(scope="module")
def model_artifact() -> Path:
    """Build the real component with its isolated fileset, pinned compiler and hardened sandbox."""
    result = run_command(["nix-build", "build-support/default.nix", "-A", "modelPackage",
        "--no-out-link", "--option", "sandbox", "true", "--option", "sandbox-fallback", "false",
        "--extra-experimental-features", "nix-command flakes"], cwd=ROOT, timeout=120)
    assert result.returncode == 0, result.diagnostic()
    return Path(result.stdout.strip())


@pytest.mark.integration
@pytest.mark.requires_nix
@pytest.mark.requires_lean("compiler")
def test_installed_core_and_codec_consumer(model_artifact: Path, lean_sysroot: Path,
                                           tmp_path: Path) -> None:
    """An unrelated consumer imports both libraries and checks a syntax roundtrip and a refusal."""
    source = tmp_path / "Consumer.lean"
    source.write_text('''import Belay.Sqlite.Model
import Belay.Sqlite.Model.Frontend.Codecs.Resolution
open Belay.Sqlite.Model
#check Conforms.setRows
#check TableExtends.project
#check Conformance.statement_atomicity
#eval match (Lean.fromJson? (Lean.toJson Syntax.Statement.commit) : Except String Syntax.Statement) with
  | .ok statement => statement == Syntax.Statement.commit
  | .error _ => false
#eval match (Lean.fromJson? (Lean.toJson (256 : Nat)) : Except String UInt8) with
  | .ok _ => false
  | .error _ => true
''')
    library = model_artifact / ".lake/build/lib/lean"
    result = run_command([str(lean_sysroot / "bin/lean"), str(source)], cwd=tmp_path,
        environment={**os.environ, "LEAN_PATH": str(library), "LEAN_SRC_PATH": str(model_artifact)}, timeout=30)
    assert result.returncode == 0, result.diagnostic()
    assert result.stdout.splitlines().count("true") == 2, result.diagnostic()
