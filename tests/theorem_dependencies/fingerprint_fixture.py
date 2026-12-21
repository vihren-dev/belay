"""Compile isolated modules and export their declaration fingerprints."""

import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def lean(runtime: Path, directory: Path, *args: str) -> subprocess.CompletedProcess[str]:
    """Run the pinned compiler with only the fixture directory on its import path."""
    return subprocess.run([runtime / "lean/bin/lean", *args], cwd=directory, text=True,
                          capture_output=True, timeout=30, env={**os.environ, "LEAN_PATH": str(directory),
                          "LEAN_SYSROOT": str((runtime / "lean").resolve())})


def compile_module(runtime: Path, directory: Path, name: str, source: str) -> None:
    """Write a module and compile all its import data in the isolated fixture."""
    path = directory / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source)
    result = lean(runtime, directory, "-R", ".", "-o", str(path.with_suffix(".olean")), str(path))
    assert result.returncode == 0, result.stdout + result.stderr


def export(runtime: Path, directory: Path, *roots: str, prefix: str = "Fixture") -> subprocess.CompletedProcess[str]:
    """Invoke the exporter on selected roots and preserve its collision diagnostic."""
    return lean(runtime, directory, "--run", str(ROOT / "tools/export_declaration_fingerprints.lean"),
                "--package", "fixture", "--prefix", prefix, "--output", "rows", *roots)
