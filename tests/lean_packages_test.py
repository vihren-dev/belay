"""Each Lean package derivation's output replays in a workspace that requires it (ADR 0010 section 7).

`build-support/lean-package.nix` builds each package under `packages/` once, and its
output is the package's Lake workspace. The runtime, the API reference and the next
package's build require these outputs. If an output misses a file that Lake needs,
Lake compiles the package's modules again in each of them, or fails on the read-only
store. The runtime root of this suite holds the outputs in the repository layout.
"""

import json
import os
from pathlib import Path
import re
import tomllib

import pytest

from tests.runtime_support import run_command

pytestmark = [pytest.mark.integration, pytest.mark.environment]

BUILT_MODULE = re.compile(r"Built (\S+)")
"""A Lake progress line for a target that Lake compiled, not replayed (as `lake_workspace.BUILT_MODULE`)."""

TIMEOUT_SECONDS = 120
"""Deadline for one replay; replaying a package takes less than a second."""

MODEL_PACKAGE = "belaySqliteModel"
"""The producer whose native facets text and surface builds consume; other packages supply binaries."""


NATIVE_PRODUCERS = ("belayCore", "belaySqliteDomain", MODEL_PACKAGE)
"""Packages with explicit module inventories whose shared libraries must replay."""


def pytest_generate_tests(metafunc: pytest.Metafunc) -> None:
    """One check for each package folder of the runtime under test, so a new package needs no new test."""
    if "package" in metafunc.fixturenames:
        root = metafunc.config.getoption("runtime_root") or metafunc.config.rootpath
        metafunc.parametrize("package", sorted(path.name for path in (root / "packages").iterdir()))


def replay_targets(lakefile: dict[str, object]) -> list[str]:
    """Libraries, executable root modules, and the model's native library facets.

    Text and surface builds need the model's native objects and shared libraries.
    Replaying those facets detects the producer omission that made each consumer
    compile the model again. Other executable packages supply finished binaries;
    their root-module replay does not request another executable link.
    """
    libraries = [f"{lakefile['name']}/{library['name']}" for library in lakefile.get("lean_lib", [])]
    native = [f"{library}:shared" for library in libraries] if lakefile["name"] in NATIVE_PRODUCERS else []
    executables = [f"+{executable.get('root', executable['name'])}" for executable in lakefile.get("lean_exe", [])]
    return [*libraries, *native, *executables]


def test_package_output_compiles_nothing(package: str, runtime_root: Path, tmp_path: Path) -> None:
    """The installed package replays its modules and required model native facets without compiling.

    PR 295 exposed a model shared-library replay failure. Lake 4.34.1 hashes
    objects in filesystem glob order; explicit selections keep that link order
    stable across filesystems. Remove this guard when Lake sorts glob expansion.
    """
    folder = runtime_root / "packages" / package
    lakefile = tomllib.loads((folder / "lakefile.toml").read_text())
    if lakefile["name"] in NATIVE_PRODUCERS:
        assert all(not pattern.endswith((".*", ".+")) for library in lakefile["lean_lib"]
                   for pattern in library.get("globs", [])), (
            "Model native libraries need explicit module selections: filesystem glob order changes their link traces")
    workspace = tmp_path / "workspace"
    workspace.mkdir()
    (workspace / "lakefile.toml").write_text(f'name = "replayCheck"\n\n[[require]]\nname = {json.dumps(lakefile["name"])}\n'
                                            f'path = {json.dumps(str(folder))}\n')
    (workspace / "lean-toolchain").write_text((folder / "lean-toolchain").read_text())
    toolchain = runtime_root / "lean/bin"
    result = run_command([str(toolchain / "lake"), "build", "--no-ansi", *replay_targets(lakefile)], cwd=workspace,
                         timeout=TIMEOUT_SECONDS, environment={"HOME": str(tmp_path), "PATH": str(toolchain)})
    assert result.returncode == 0, result.diagnostic()
    assert BUILT_MODULE.findall(result.stdout) == [], (
        f"Lake compiled modules of {package}; its derivation output misses files that Lake needs:\n"
        + result.diagnostic())


def test_installed_core_and_codec_consumer(runtime_root: Path, tmp_path: Path) -> None:
    """Import the core and codec from the model output of build-support/lean-package.nix.

    A consumer outside Lake checks that the installed libraries suffice for a syntax roundtrip
    and for the rejection of a JSON integer outside the UInt8 range.
    """
    source = tmp_path / "Consumer.lean"
    source.write_text('''import Belay.Sqlite.Model
import Belay.Sqlite.Model.Codec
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
    model_artifact = runtime_root / "packages/belay-sqlite-model"
    domain_artifact = runtime_root / "packages/belay-sqlite-domain"
    packages = (model_artifact, domain_artifact)
    environment = {**os.environ,
                   "LEAN_PATH": os.pathsep.join(str(path / ".lake/build/lib/lean") for path in packages),
                   "LEAN_SRC_PATH": os.pathsep.join(map(str, packages))}
    result = run_command([str(runtime_root / "lean/bin/lean"), str(source)], cwd=tmp_path,
                         environment=environment, timeout=30)
    assert result.returncode == 0, result.diagnostic()
    assert result.stdout.splitlines().count("true") == 2, result.diagnostic()
