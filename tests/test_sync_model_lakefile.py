"""Check the model manifest sync command on a small Lake package."""

from pathlib import Path
import subprocess
import sys

import pytest

SCRIPT: Path = Path(__file__).resolve().parents[1] / "tools/sync_model_lakefile.py"
"""The sync command used by model package developers."""


@pytest.mark.unit
@pytest.mark.timeout(10)
@pytest.mark.parametrize(("entries", "diagnostic"), [
    (["Belay.B"], "missing: Belay.A"),
    (["Belay.A", "Belay.B", "Belay.Codec"], "extra: Belay.Codec"),
    (["Belay.B", "Belay.A"], "out of order: Belay.B precedes Belay.A"),
    (["Belay.A", "Belay.A", "Belay.B"], "extra: Belay.A"),
])
def test_check_and_repair(tmp_path: Path, entries: list[str], diagnostic: str) -> None:
    """Check that sync reports drift, then restores exactly the sorted globs on repeated runs."""
    directory = tmp_path / "Belay"
    directory.mkdir()
    for module in ["A", "B", "Codec"]:
        (directory / f"{module}.lean").touch()
    prefix = (
        '# Keep the order of the libraries.\n[[lean_lib]]\nname = "Belay.Sqlite.Model.Codec"\n'
        'roots = ["Belay.Codec"]\nglobs = []\n\n[[lean_lib]]\nname = "Belay.Sqlite.Model"\n'
        'roots = ["Belay.B"]\nglobs = [\n  # The model sources.\n'
    )
    suffix = '] # End of model globs.\nmoreLeanArgs = []\n'
    synced = prefix + '  "Belay.A",\n  "Belay.B",\n' + suffix
    stale = prefix + "".join(f'  "{module}",\n' for module in entries) + suffix
    lakefile = tmp_path / "lakefile.toml"
    command = [sys.executable, str(SCRIPT), "--lakefile", str(lakefile)]
    lakefile.write_text(stale)
    check = subprocess.run([*command, "--check"], capture_output=True, text=True, timeout=3)
    assert check.returncode == 1
    assert diagnostic in check.stderr
    assert "python3 tools/sync_model_lakefile.py" in check.stderr
    assert lakefile.read_text() == stale
    for _ in range(2):
        subprocess.run(command, check=True, timeout=3)
        assert lakefile.read_text() == synced
        subprocess.run([*command, "--check"], check=True, timeout=3)
