"""Delivery failures from the observability uploader remain safe to diagnose and retry."""

from pathlib import Path
from urllib.error import URLError

import pytest

from tests.observability_support import observation, receiver
from tools.observability_upload import upload_pending

pytestmark = [pytest.mark.integration, pytest.mark.timeout(30)]


def test_transport_error_reports_only_the_cause_type(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str]) -> None:
    """The uploader identifies transport failures without disclosing the endpoint or error text."""
    directory = observation(tmp_path)
    endpoint = "https://private.example"
    message = "private connection detail"
    monkeypatch.setenv("BELAY_CLICKHOUSE_URL", endpoint)

    def refuse(deadline: float) -> None:
        """Simulate a transport failure with sensitive connection details."""
        raise URLError(ConnectionRefusedError(message))

    monkeypatch.setattr("tools.observability_upload.create_schema", refuse)
    assert not upload_pending(tmp_path)
    diagnostic = capsys.readouterr().err
    assert "delivery failed (URLError, ConnectionRefusedError)" in diagnostic
    assert endpoint not in diagnostic and message not in diagnostic
    assert not (directory / ".uploaded").exists()


def test_schema_denial_retains_observations(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A schema permission failure prevents inserts and receipts, so the same files can retry."""
    directory = observation(tmp_path)
    with receiver(deny_schema=True) as (url, rows):
        monkeypatch.setenv("BELAY_CLICKHOUSE_URL", url)
        assert not upload_pending(tmp_path)
        assert rows == []
        assert not (directory / ".uploaded").exists()
    with receiver() as (url, rows):
        monkeypatch.setenv("BELAY_CLICKHOUSE_URL", url)
        assert upload_pending(tmp_path)
        assert len(rows) == 2
