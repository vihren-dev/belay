"""Compile the optional SQLite migration fixtures and audit their theorem dependencies."""

from pathlib import Path
import re

from tests.runtime_support import run_command
from tests.surface_support import ROOT, module_setup

LOGICAL_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
"""Logical principles permitted in the checked client theorems."""

Modules = dict[str, list[list[str]]]


def elaborate(runtime: Path, directory: Path, name: str, modules: Modules) -> str:
    """Check one module against the installed packages and expose it to later checks."""
    base = ROOT / ("packages/belay-sqlite-migration" if name.startswith("SqliteMigration.") else "tests/sqlite")
    # The existing unordered LIMIT fixture deliberately triggers the editor warning.
    fixture = name == "ApplicationBranchKinds"
    if fixture:
        base = ROOT / "tests/surface/Programs/Reasoning"
    source = base / (name.replace(".", "/") + ".lean")
    output = directory / f"{name}.olean"
    setup = module_setup(runtime, directory, module=name, extra_modules=modules)
    result = run_command(
        [str(runtime / "lean/bin/lean"), f"--setup={setup}", f"-DwarningAsError={str(not fixture).lower()}", "-DmaxHeartbeats=100000",
         "-R", str(base), "-o", str(output), str(source)], cwd=directory, timeout=45)
    assert result.returncode == 0, result.diagnostic()
    if fixture:
        warnings = [line for line in result.stdout.splitlines() if "warning:" in line]
        assert len(warnings) == 1 and "no ORDER BY" in warnings[0], result.diagnostic()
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
        assert {name.strip() for name in used[1].split(",")} <= LOGICAL_AXIOMS, result.diagnostic()
