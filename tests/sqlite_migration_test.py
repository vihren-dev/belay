"""Check the optional connection comparison against both installed engines."""

from pathlib import Path
import re

import pytest

from tests.runtime_support import run_command
from tests.surface_support import ROOT, module_setup

pytestmark = [pytest.mark.integration, pytest.mark.requires_lean("compiler"), pytest.mark.timeout(180)]


def test_transaction_clients(runtime_root: Path, tmp_path: Path) -> None:
    """Check adaptive clients and sample fidelity under a 100,000-heartbeat ceiling.

    The bridge is disposable. Only this test loads both the replacement and
    the public reference. Each module has its own wall-clock deadline.
    """
    base = ROOT / "packages/belay-sqlite-migration"
    modules: dict[str, list[list[str]]] = {}
    lean = str(runtime_root / "lean/bin/lean")
    for leaf in ("Interaction", "Controls", "Acceptance"):
        name = f"SqliteMigration.{leaf}"
        setup = module_setup(runtime_root, tmp_path, module=name, extra_modules=modules)
        source = base / "SqliteMigration" / f"{leaf}.lean"
        output = tmp_path / f"{leaf}.olean"
        result = run_command(
            [lean, f"--setup={setup}", "-DwarningAsError=true", "-DmaxHeartbeats=100000", "-R", str(base),
             "-o", str(output), str(source)], cwd=tmp_path, timeout=45)
        assert result.returncode == 0, result.diagnostic()
        modules[name] = [[str(output)]]
    audit = tmp_path / "Check.lean"
    claims = ("transaction_clients", "transaction_sample")
    audit.write_text("import SqliteMigration.Acceptance\n" + "".join(
        f"#print axioms SqliteMigration.{name}\n" for name in claims))
    setup = module_setup(runtime_root, tmp_path, module="Check", extra_modules=modules)
    result = run_command([lean, f"--setup={setup}", str(audit)], cwd=tmp_path, timeout=30)
    assert result.returncode == 0, result.diagnostic()
    for claim in claims:
        used = re.search(rf"'SqliteMigration\.{claim}' depends on axioms: \[([^\]]*)\]", result.stdout)
        assert used is not None, result.diagnostic()
        assert set(used[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
