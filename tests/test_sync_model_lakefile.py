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
    (["Belay.Sqlite.Model.B"], "missing: Belay.Sqlite.Model.A"),
    (["Belay.Sqlite.Model.A", "Belay.Sqlite.Model.B", "Belay.Sqlite.Model.Codec.Values"],
     "extra: Belay.Sqlite.Model.Codec.Values"),
    (["Belay.Sqlite.Model.B", "Belay.Sqlite.Model.A"],
     "out of order: Belay.Sqlite.Model.B precedes Belay.Sqlite.Model.A"),
    (["Belay.Sqlite.Model.A", "Belay.Sqlite.Model.A", "Belay.Sqlite.Model.B"], "extra: Belay.Sqlite.Model.A"),
])
def test_check_and_repair(tmp_path: Path, entries: list[str], diagnostic: str) -> None:
    """Check that sync reports drift, then restores exactly the sorted globs on repeated runs."""
    directory = tmp_path / "Belay/Sqlite/Model"
    directory.mkdir(parents=True)
    for module in ["A", "B", "Codec"]:
        (directory / f"{module}.lean").touch()
    (directory / "Codec").mkdir()
    (directory / "Codec/Values.lean").touch()
    prefix = (
        '# Keep the order of the libraries.\n[[lean_lib]]\nname = "Belay.Sqlite.Model.Codec"\n'
        'roots = ["Belay.Sqlite.Model.Codec"]\nglobs = []\n\n[[lean_lib]]\nname = "Belay.Sqlite.Model"\n'
        'roots = ["Belay.Sqlite.Model", "Belay.Sqlite.Model.Exec", "Belay.Sqlite.Model.Finders"]\nglobs = [\n'
        '  # The model sources.\n'
    )
    suffix = '] # End of model globs.\nmoreLeanArgs = []\n'
    synced = prefix + '  "Belay.Sqlite.Model.A",\n  "Belay.Sqlite.Model.B",\n' + suffix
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
