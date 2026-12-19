"""Compile isolated Lean modules for integration fixtures."""

import os
from pathlib import Path
import subprocess


def lean(runtime: Path, directory: Path, *args: str) -> subprocess.CompletedProcess[str]:
    """Run the pinned compiler with only the fixture directory on its import path."""
    return subprocess.run([runtime / "lean/bin/lean", *args], cwd=directory, text=True,
                          capture_output=True, timeout=30, env={**os.environ, "LEAN_PATH": str(directory),
                          "LEAN_SYSROOT": str((runtime / "lean").resolve())})


def compile_module(runtime: Path, directory: Path, name: str, source: str) -> None:
    """Write a module and compile its import data in the isolated fixture."""
    path = directory / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source)
    result = lean(runtime, directory, "-R", ".", "-o", str(path.with_suffix(".olean")), str(path))
    assert result.returncode == 0, result.stdout + result.stderr
