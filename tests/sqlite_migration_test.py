"""Check the disposable connection and cleanup comparisons against both installed engines."""

from hashlib import sha256
from pathlib import Path
import re

import pytest

from tests.runtime_support import run_command
from tests.surface_support import ROOT, module_setup

LOGICAL_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
"""Logical principles permitted in the checked client theorems."""

pytestmark = [pytest.mark.integration, pytest.mark.requires_lean("compiler"), pytest.mark.timeout(180)]

Modules = dict[str, list[list[str]]]


def elaborate(runtime: Path, directory: Path, name: str, modules: Modules) -> str:
    """Check one module against the installed packages and expose it to later checks."""
    base = ROOT / ("packages/belay-sqlite-migration" if name.startswith("SqliteMigration.") else "tests/sqlite")
    source = base / (name.replace(".", "/") + ".lean")
    output = directory / f"{name}.olean"
    setup = module_setup(runtime, directory, module=name, extra_modules=modules)
    result = run_command(
        [str(runtime / "lean/bin/lean"), f"--setup={setup}", "-DwarningAsError=true", "-DmaxHeartbeats=100000",
         "-R", str(base), "-o", str(output), str(source)], cwd=directory, timeout=45)
    assert result.returncode == 0, result.diagnostic()
    modules[name] = [[str(output)]]
    return result.stdout


def check_axioms(runtime: Path, directory: Path, modules: Modules, entry: str, claims: tuple[str, ...]) -> None:
    """Require a kernel report for each named claim, allowing only Lean's standard axioms."""
    audit = directory / "Check.lean"
    audit.write_text(f"import {entry}\n" + "".join(f"#print axioms SqliteMigration.{name}\n" for name in claims))
    setup = module_setup(runtime, directory, module="Check", extra_modules=modules)
    result = run_command([str(runtime / "lean/bin/lean"), f"--setup={setup}", str(audit)], cwd=directory, timeout=30)
    assert result.returncode == 0, result.diagnostic()
    for claim in claims:
        target = f"'SqliteMigration.{claim}'"
        if f"{target} does not depend on any axioms" in result.stdout:
            continue
        used = re.search(rf"{re.escape(target)} depends on axioms: \[([^\]]*)\]", result.stdout)
        assert used is not None, result.diagnostic()
        assert set(used[1].split(", ")) <= LOGICAL_AXIOMS, result.diagnostic()


@pytest.fixture(scope="module")
def bridge(runtime_root: Path, tmp_path_factory: pytest.TempPathFactory) -> Modules:
    """Compile the two shared reference adapters once per migration suite."""
    directory = tmp_path_factory.mktemp("bridge")
    modules: Modules = {}
    for leaf in ("Interaction", "Controls"):
        elaborate(runtime_root, directory, f"SqliteMigration.{leaf}", modules)
    return modules


def test_transaction_clients(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check adaptive transaction clients and sample fidelity under a 100,000-heartbeat ceiling."""
    modules = bridge.copy()
    entry = "SqliteMigration.Acceptance"
    elaborate(runtime_root, tmp_path, entry, modules)
    check_axioms(runtime_root, tmp_path, modules, entry, ("transaction_clients", "transaction_sample"))


def test_cleanup_text(runtime_root: Path, tmp_path: Path) -> None:
    """Check translation of the schema, seeded rows and every command through Belay's public SQL frontend."""
    modules: Modules = {}
    elaborate(runtime_root, tmp_path, "Text", modules)
    claims = ("Text.schema_exact", "Text.seed_exact", "Text.request_exact")
    check_axioms(runtime_root, tmp_path, modules, "Text", claims)


def test_cleanup_clients(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check the correspondence and unique sample for every scoped adaptive client, including exact survivors."""
    modules = bridge.copy()
    for leaf in ("CleanupCount", "CleanupCountDelete", "Cleanup"):
        elaborate(runtime_root, tmp_path, f"SqliteMigration.{leaf}", modules)
    check_axioms(runtime_root, tmp_path, modules, "SqliteMigration.Cleanup",
                 ("Cleanup.clients", "Cleanup.sample", "CleanupCount.survivors"))


def test_cleanup_prefixes(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check Cleanup.play against the reference sampler and 24 stored SQLite traces after every command.

    The native projection uses the central harness p4/cleanup workloads at belay-evidence d9a9b5333efb.
    Pair each application run with its independent ordered readback run. The digest covers all 176
    TSV lines with LF endings, including the 24 initial states and 24 delivered errors.
    This regression fixture detects accidental divergence. It provides no tamper protection.
    """
    trace = elaborate(runtime_root, tmp_path, "Comparison", bridge.copy())
    assert len(trace.splitlines()) == 176, trace
    expected = "1881431e79e35a67f2f7d73a7998170caf1ecb77999680593344c54cdc55a9a2"
    assert sha256(trace.encode()).hexdigest() == expected, trace
