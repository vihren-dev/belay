"""The authored coverage cases of name resolution (`conformance.authored_resolution`, ADR 0008).

Each case is recorded natively as a version 5 record with the error phase of each
statement, names requirement identifiers of the pinned documentation, and replays
through resolution and the execution semantics. All cases agree, including their error phases.
"""

import json
from pathlib import Path

import pytest

from conformance.authored_resolution import definitions, records
from conformance.corpus import replay
from conformance.requirement_coverage import resolved_ids

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.requires_lean,
              pytest.mark.requires_native("translation-program", "sqlite3")]
ROOT = Path(__file__).resolve().parents[1]


def test_coverage_cases_record_phases_and_agree(runtime_root: Path) -> None:
    """Every case is a version 5 record with resolvable requirements and a phase on each error;
    the model must agree with every case, including the invalid column default."""
    recorded = records()
    assert [record["name"] for record in recorded] == [case.name for case in definitions()]
    resolved_ids(recorded, json.loads((ROOT / "conformance/requirements-3.51.0.json").read_text()))
    for record in recorded:
        assert record["nativeVersion"] == 5 and record["requirements"]
        assert all((event["phase"] is None) == (event["primaryCode"] == 0) for event in record["trace"])
    report = replay(recorded, runtime_root)
    assert report["counts"] == {"AGREE": len(recorded)}
    phases = {record["name"]: record["trace"][-1]["phase"] for record in recorded}
    assert phases["commit-without-transaction"] == phases["add-not-null-to-rows"] == "step"
    assert phases["nonconstant-default"] == "prepare"
    assert phases["table-exists"] == phases["add-limit-before-duplicate"] == "prepare"
