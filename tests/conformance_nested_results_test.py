"""Check nested SELECT dispatch against SQLite 3.51.0, including its refusal controls."""

import json
from pathlib import Path
import subprocess
import sys

import pytest

from conformance import authored_expression_results as expression, authored_nested_results as nested
from conformance.authored_parameters import ParameterCase
from conformance.authored_queries import QueryCase, records as query_records
from conformance.case_format import Json
from conformance.requirement_coverage import resolved_ids
from judge.compare import case_verdict
from judge.records import subject_input

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.requires_lean,
              pytest.mark.requires_native("translation-program", "sqlite3")]
REQUIREMENTS = Path(__file__).resolve().parents[1] / "conformance/requirements-3.51.0.json"
"""SQLite requirements referenced by the authored cases."""
PREDICT_TIMEOUT_SECONDS = 60
"""Maximum time for the subject to predict one case."""
ADMITTED_CONTROLS = {"nested-control-expression"}
"""Nested controls for which the subject now gives a modeled result."""


@pytest.mark.parametrize("case", [*nested.definitions(), *nested.bound_cases()], ids=lambda case: case.name)
def test_nested_verdict(runtime_root: Path, case: QueryCase | ParameterCase) -> None:
    """Check that the subject agrees on nested results and the scalar control, and refuses the other controls."""
    refused = case in nested.control_cases() and case.name not in ADMITTED_CONTROLS
    expected = "MODEL_UNSUPPORTED" if refused else "AGREE"
    check_verdict(runtime_root, nested.record(case), expected)


@pytest.mark.parametrize("case", expression.definitions(), ids=lambda case: case.name)
def test_expression_verdict(runtime_root: Path, case: QueryCase) -> None:
    """Check that the subject predicts native scalar and IN samples on both kinds of enclosing key."""
    record, = query_records([case], part="expression-results")
    check_verdict(runtime_root, record, "AGREE")


def check_verdict(runtime_root: Path, record: dict[str, Json], expected: str) -> None:
    """Check the case's requirement references and compare the subject with the recorded result."""
    resolved_ids([record], json.loads(REQUIREMENTS.read_text()))
    result = subprocess.run([sys.executable, "-m", "conformance.predict", "--runtime", str(runtime_root)],
                            input=json.dumps(subject_input(record)) + "\n", capture_output=True, text=True,
                            timeout=PREDICT_TIMEOUT_SECONDS, check=True)
    assert case_verdict(record, json.loads(result.stdout)).name == expected
