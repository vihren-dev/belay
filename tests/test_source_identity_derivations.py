"""Test that changes invalidate only the Nix packages and checks that consume them."""

import json
from pathlib import Path
import shutil

import pytest

from tests.runtime_support import run_command
from tests.test_source_identity import IGNORED, ROOT

pytestmark = [pytest.mark.integration, pytest.mark.environment, pytest.mark.requires_nix]


def test_parser_change_rebuilds_only_the_packages_that_compile_it(tmp_path: Path) -> None:
    """The parser feeds the text, surface and optional reader builds. Changes in the
    native bridge or its fixtures must leave the ordinary packages reusable."""
    root = tmp_path / "repository"
    shutil.copytree(ROOT, root, ignore=shutil.ignore_patterns(*IGNORED, "reviews"), symlinks=True)

    def drv_paths() -> dict[str, str]:
        """The ordinary package, optional library, consumer and report derivations."""
        names = ("modelPackage", "textPackage", "surfacePackage", "nativeImport.library",
                 "nativeImport.consumer", "tests.nativeImport")
        body = " ".join(f'"{name}" = (set.{name}).drvPath;' for name in names)
        expression = (f"let set = import {json.dumps(str(root / 'build-support/default.nix'))} "
                      f"{{ root = /. + {json.dumps(str(root))}; }}; in {{ {body} }}")
        result = run_command(["nix", "eval", "--offline", "--impure", "--json", "--extra-experimental-features",
                              "nix-command flakes", "--expr", expression], cwd=ROOT, timeout=120)
        if result.returncode:
            raise ValueError(result.diagnostic())
        return json.loads(result.stdout)

    before = drv_paths()
    optional = {"nativeImport.library", "nativeImport.consumer", "tests.nativeImport"}
    for target, affected in [
        (next((root / "parser/generated").glob("tokenizers/*/token_names.inc")), {"textPackage", "surfacePackage"} | optional),
        (root / "packages/belay-sqlite-native/image.c", optional),
        (root / "tests/native-import/fixtures.py", {"tests.nativeImport"}),
    ]:
        target.write_text(target.read_text() + "\n")
        after = drv_paths()
        assert {name for name in before if before[name] != after[name]} == affected, target
        before = after


def test_surface_fixture_changes_only_consuming_suites(tmp_path: Path) -> None:
    """Check the fixture closure in build-support/surface-fixtures.nix and its surfaceSuite inputs
    in build-support/tests.nix. Only surfaceSchemaChecks reaches CheckConsumerSize.
    The two SQL root suites use SqlFileProbe through a Python helper.
    The derived-column fixtures bring LowercaseFilters into surfaceAutomation."""
    root = tmp_path / "repository"
    shutil.copytree(ROOT, root, ignore=shutil.ignore_patterns(*IGNORED, "reviews", ".direnv"), symlinks=True)
    names = [name for name in json.loads((root / "tests/nix_suites.json").read_text())
             if name.startswith("surface")]
    body = " ".join(f"{name} = set.tests.{name}.drvPath;" for name in names)
    expr = (f"let set = import {json.dumps(str(root / 'build-support/default.nix'))} "
            f"{{ root = /. + {json.dumps(str(root))}; }}; in {{ {body} }}")

    def drv_paths() -> dict[str, str]:
        """Evaluate the real suite definitions on the fixture tree of this test."""
        result = run_command(["nix", "eval", "--offline", "--impure", "--json",
                              "--extra-experimental-features", "nix-command flakes", "--expr", expr],
                             cwd=ROOT, timeout=120)
        assert result.returncode == 0, result.diagnostic()
        return json.loads(result.stdout)

    before = drv_paths()
    for fixture, consumers in [
        ("CheckConsumerSize.lean", {"surfaceSchemaChecks"}),
        ("SqlFileProbe.lean", {"surface", "surfaceAutomation"}),
        ("LowercaseFilters.lean", {"surfaceAssertions", "surfaceClaims", "surfaceAutomation"}),
    ]:
        path, = (root / "tests/surface").rglob(fixture)
        path.write_text(path.read_text() + "\n")
        after = drv_paths()
        assert {name for name in names if before[name] != after[name]} == consumers, fixture
        before = after
