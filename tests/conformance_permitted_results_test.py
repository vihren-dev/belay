"""Native evidence for the queries whose result is one permitted result (ADR 0035, slice 2)."""

import json
from pathlib import Path
import subprocess
import sys

import pytest

from conformance import authored_permitted_results
from conformance.requirement_coverage import resolved_ids
from judge.compare import case_verdict
from judge.records import subject_input

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.requires_lean,
              pytest.mark.requires_native("translation-program", "sqlite3")]
ROOT = Path(__file__).resolve().parents[1]
"""The repository root, from which the test reads conformance/requirements-3.51.0.json."""
PREDICT_TIMEOUT_SECONDS = 300
"""One predict run over all cases of the module."""

NESTED_AGREEMENTS = {"permitted-control-derived-source", "permitted-control-common-table",
                     "permitted-control-view", "permitted-control-compound-term",
                     "permitted-control-subquery"}
"""Linked SELECT dispatch supplies the sample for these former refusal controls."""


def test_permitted_result_verdicts_of_the_judge(runtime_root: Path) -> None:
    """Check the judge's verdict for each authored SQL case. The sample of a permitted result
    and the integer overflow that occurs in every order must agree with native SQLite.
    The derived, CTE, view, compound and expression subquery controls agree. Other controls cover
    a hidden sort key, different sort keys for equal grouped outputs, a bare column next to an
    aggregate and order-dependent overflow."""
    records = authored_permitted_results.records()
    assert [record["name"] for record in records] == [case.name for case in
                                                     authored_permitted_results.definitions()
                                                     + authored_permitted_results.bound_cases()]
    resolved_ids(records, json.loads((ROOT / "conformance/requirements-3.51.0.json").read_text()))
    lines = "".join(json.dumps(subject_input(record), sort_keys=True) + "\n" for record in records)
    result = subprocess.run([sys.executable, "-m", "conformance.predict", "--runtime", str(runtime_root)],
                            input=lines, capture_output=True, text=True, timeout=PREDICT_TIMEOUT_SECONDS, check=False)
    assert result.returncode == 0, result.stderr
    verdicts = {record["name"]: case_verdict(record, json.loads(line))
                for record, line in zip(records, result.stdout.splitlines(), strict=True)}
    controls = {case.name for case in authored_permitted_results.control_cases()} - NESTED_AGREEMENTS
    assert {name: verdict.name for name, verdict in verdicts.items() if verdict.name != "AGREE"} == \
        dict.fromkeys(sorted(controls), "MODEL_UNSUPPORTED"), verdicts
