"""Apply the Foundations compiler policy to Relational and standalone Lean fixtures."""

import os
from pathlib import Path
import subprocess
import tempfile

RUNTIME = Path(__file__).resolve().parents[1] / "foundations/audit/Runtime.lean"


def runtime() -> str:
    """Extend the Foundations selector without changing its trust policy."""
    source = RUNTIME.read_text()
    original = "(`FoundationTests).isPrefixOf mod"
    if source.count(original) != 1:
        raise ValueError(f"check the module selector in {RUNTIME}")
    return source.replace(original, "(`BelayRelational).isPrefixOf mod || "
                          "(`RelationalTests).isPrefixOf mod || mod == `RelationalFixture")


def checked_fixture(lean: str, source: str) -> str:
    """Audit the compiled fixture, including its private definitions, before accepting its output."""
    with tempfile.TemporaryDirectory(prefix="relational-lean-") as temp:
        path = Path(temp) / "RelationalFixture.lean"
        path.write_text(source)
        result = subprocess.run([lean, "-DwarningAsError=true", "-o", "RelationalFixture.olean", path.name],
                                cwd=temp, capture_output=True, text=True, timeout=90)
        if result.returncode:
            raise RuntimeError(result.stdout[:1000] + result.stderr[:500])
        audit = subprocess.run([lean, "-DwarningAsError=true", "--stdin"], text=True, cwd=temp,
                               env={**os.environ, "LEAN_PATH": temp + os.pathsep + os.environ["LEAN_PATH"]},
                               input="import RelationalFixture\n" + runtime(),
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
        if audit.returncode or "MODULE RelationalFixture " not in audit.stdout:
            raise ValueError(f"Fixture trust check failed: {audit.stdout[-1200:]}")
        print("Compiled fixture passed the runtime audit")
        return result.stdout
