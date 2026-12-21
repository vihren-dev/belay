"""Check the optional SQLite reader through an external Lean executable."""

from pathlib import Path
import sys

import pytest

from tests.runtime_support import run_command


@pytest.mark.integration
@pytest.mark.timeout(60)
def test_native_import_consumer(runtime_root: Path, tmp_path: Path) -> None:
    """The consumer checks file and byte imports, stored values and invalid images."""
    fixtures = Path(__file__).parent / "native-import/fixtures.py"
    created = run_command([sys.executable, str(fixtures), str(tmp_path)], cwd=tmp_path, timeout=10)
    assert created.returncode == 0, created.diagnostic()
    consumer = runtime_root / ".lake/build/bin/import-test"
    result = run_command([str(consumer), str(tmp_path / "sample.sqlite"), str(tmp_path / "invalid.sqlite")],
                         cwd=tmp_path, timeout=40)
    assert result.returncode == 0, result.diagnostic()
