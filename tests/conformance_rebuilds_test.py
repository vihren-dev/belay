"""Native and kernel evidence for the table rebuild of the guide (ADR 0019, D4, part 3)."""

import json
from pathlib import Path
import subprocess
import sys

import pytest

from conformance import authored_rebuilds
from conformance.model_check import compiled_many, prove_all
from conformance.native_replay import prepare
from conformance.requirement_coverage import resolved_ids
from conformance.sql_text import runtime_translator
from judge.compare import case_verdict
from judge.records import subject_input

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.kernel,
              pytest.mark.requires_lean, pytest.mark.requires_native("translation-program", "sqlite3")]
ROOT = Path(__file__).resolve().parents[1]
"""The repository root, from which the test reads conformance/requirements-3.51.0.json."""
PREDICT_TIMEOUT_SECONDS = 300
"""One predict run over all cases of the module."""


def test_rebuild_verdicts_of_the_judge(runtime_root: Path) -> None:
    """The subject's prediction of every rebuild case, judged as the judge does it: the unsafe rebuild cascades,
    the corrected rebuild keeps the rows and finds the expected violations, the pragma in a transaction changes
    nothing, a rename of the old table moves the foreign keys of its children, a view blocks the rename, and a rollback
    restores the tables. All cases agree with SQLite, including a direct DROP COLUMN on the parent."""
    records = authored_rebuilds.records()
    assert [record["name"] for record in records] == [case.name for case in authored_rebuilds.definitions()]
    resolved_ids(records, json.loads((ROOT / "conformance/requirements-3.51.0.json").read_text()))
    lines = "".join(json.dumps(subject_input(record), sort_keys=True) + "\n" for record in records)
    result = subprocess.run([sys.executable, "-m", "conformance.predict", "--runtime", str(runtime_root)],
                            input=lines, capture_output=True, text=True, timeout=PREDICT_TIMEOUT_SECONDS, check=False)
    assert result.returncode == 0, result.stderr
    verdicts = {record["name"]: case_verdict(record, json.loads(line))
                for record, line in zip(records, result.stdout.splitlines(), strict=True)}
    assert len(verdicts) == len(records)
    assert all(verdict.name == "AGREE" for verdict in verdicts.values()), verdicts


def test_rebuild_cases_in_the_kernel(runtime_root: Path, tmp_path: Path) -> None:
    """The cases whose database holds tables only agree in the kernel and are proved there: the model's catalog and
    rows after each statement of the rebuild are those of SQLite, with enforcement on and off."""
    translator = runtime_translator(runtime_root)
    prepared = []
    for record in authored_rebuilds.records():
        case, error = prepare(record, translator)
        if record["name"] == "rebuild-drop-column-instead":
            assert case is not None, error
        if case is not None:
            prepared.append(case)
    assert len(prepared) >= 8
    answers = compiled_many(prepared, runtime_root, emit_lean=True)
    assert all(answer["verdict"] == "AGREE" for answer in answers), [answer["verdict"] for answer in answers]
    prove_all([answer["caseLean"] for answer in answers], runtime_root, tmp_path, cases=prepared, name="Rebuilds")
