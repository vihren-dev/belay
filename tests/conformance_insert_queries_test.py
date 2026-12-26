"""Native and kernel evidence for INSERT from a query (ADR 0019, D4, amended 2026-10-25)."""

import json
from pathlib import Path

import pytest

from conformance import authored_insert_queries
from conformance.model_assertions import FOOTER, HEADER, case_assertions
from conformance.model_check import compiled_many, kernel_check, prove_all
from conformance.native_record import record_sql
from conformance.native_replay import model_case, prepare
from conformance.requirement_coverage import resolved_ids
from conformance.sql_text import runtime_translator

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.kernel,
              pytest.mark.requires_lean, pytest.mark.requires_native("translation-program", "sqlite3")]
ROOT = Path(__file__).resolve().parents[1]
"""The repository root, from which the test reads conformance/requirements-3.51.0.json."""
UNMODELED = {"insert-query-sorted-without-index",
             "insert-query-sorted-with-index", "insert-query-transfer-with-rowid-gap",
             "insert-query-transfer-column-list", "insert-query-trigger-two-orders"}
"""The cases whose source the model does not describe. For example,
an ORDER BY over a source that may fail has no known failing row, and
SQLite's transfer optimization copies rows under the rowids of the source. A trigger with a source
that SQLite may read in two orders has no description either: its log depends on the order."""
ORDER_CASES = {"insert-query-index-order", "insert-query-index-order-keeps-other-rows"}
"""The cases whose native rows follow the index of the source, not its scan: the model agrees only
through its second execution."""


def test_insert_query_native_and_kernel_verdicts(runtime_root: Path, tmp_path: Path) -> None:
    """INSERT from a query agrees with native SQLite in every case that the model describes, also
    where SQLite read the source by an index (the model's second execution); the cases it does not
    describe stay unmodeled. The kernel checks both verdict classes over the runner's decoded cases
    and their original JSON."""
    records = authored_insert_queries.records()
    assert [record["name"] for record in records] == [case.name for case in authored_insert_queries.definitions()]
    assert ORDER_CASES | UNMODELED <= {record["name"] for record in records}
    resolved_ids(records, json.loads((ROOT / "conformance/requirements-3.51.0.json").read_text()))
    translator = runtime_translator(runtime_root)
    prepared = []
    for record in records:
        case, answer = prepare(record, translator)
        assert case is not None and case["outputs"] is not None and case["continues"], (record["name"], answer)
        prepared.append(case)
    answers = compiled_many(prepared, runtime_root, emit_lean=True)
    agreeing_cases, agreeing_terms, boundaries = [], [], []
    for index, (record, case, answer) in enumerate(zip(records, prepared, answers, strict=True)):
        unmodeled = record["name"] in UNMODELED
        assert answer["verdict"] == ("MODEL_UNSUPPORTED" if unmodeled else "AGREE"), (record["name"], answer)
        if unmodeled:
            boundaries.append(f"namespace Boundary{index}\n" +
                case_assertions(answer["caseLean"], json.dumps(case, ensure_ascii=False), expected=False) +
                "theorem sourceUnsupported : classifyCase fixture = .modelUnsupported := by decide +kernel\n"
                f"#print axioms sourceUnsupported\nend Boundary{index}\n")
        else:
            agreeing_cases.append(case)
            agreeing_terms.append(answer["caseLean"])
    assert len(boundaries) == len(UNMODELED)
    prove_all(agreeing_terms, runtime_root, tmp_path, cases=agreeing_cases, name="InsertQueries")
    destination = tmp_path / "InsertQueryBoundaries.lean"
    destination.write_text(HEADER + "".join(boundaries) + FOOTER)
    output = kernel_check(runtime_root, destination)
    assert output.count("sourceUnsupported' depends on axioms") == len(UNMODELED)


@pytest.mark.timeout(20)
@pytest.mark.parametrize("indexed", [False, True])
def test_insert_select_tie_before_limit(runtime_root: Path, indexed: bool) -> None:
    """Check Query.windowProductions through compiled_many against both native access paths."""
    setup = ("CREATE TABLE src(x INT,k INT); CREATE TABLE dst(x INT);"
             "INSERT INTO src VALUES (10,0),(20,0);")
    if indexed:
        setup += "CREATE INDEX idx_kx_desc ON src(k ASC,x DESC);"
    translator = runtime_translator(runtime_root)
    for offset, expected in enumerate((20, 10, None) if indexed else (10, 20, None)):
        sql = (f"INSERT INTO dst SELECT x FROM src ORDER BY k ASC LIMIT 1 OFFSET {offset};"
               "SELECT x FROM dst;")
        # Capture state directly. The output recorder requires visible ORDER BY keys.
        record = record_sql(setup, sql, name="tied-insert", outputs=False)
        trace = record["trace"]
        assert isinstance(trace, list) and len(trace) == 2
        assert all(isinstance(event, dict) and event["primaryCode"] == 0 for event in trace)
        assert isinstance(trace[1], dict)
        assert trace[1]["rows"] == ([] if expected is None else [[{"integer": {"value": expected}}]])
        # Both commands succeeded. The same trace applies to the continuing runner,
        # which checks the recorded database against every permitted execution.
        case = {**model_case(record, translator), "continues": True}
        assert compiled_many([case], runtime_root)[0]["verdict"] == "AGREE"


@pytest.mark.timeout(20)
@pytest.mark.parametrize("indexed", [False, True])
def test_order_sensitive_aggregate_copy(runtime_root: Path, indexed: bool) -> None:
    """Check both orders of Query.aggregateAttempts through a covering index and a scan."""
    setup = ("CREATE TABLE s(x INT,y,z); CREATE TABLE t(n INT,s TEXT);"
             "INSERT INTO s(x) VALUES(10),(20);")
    if indexed:
        setup += "CREATE INDEX ix ON s(x DESC);"
    sql = "INSERT INTO t SELECT count(*),group_concat(x) FROM s; SELECT * FROM t;"
    record = record_sql(setup, sql, name="aggregate-copy", outputs=False)
    trace = record["trace"]
    assert isinstance(trace, list) and len(trace) == 2
    assert all(isinstance(event, dict) and event["primaryCode"] == 0 for event in trace)
    assert isinstance(trace[1], dict)
    expected = b"20,10" if indexed else b"10,20"
    assert trace[1]["rows"] == [[{"integer": {"value": 2}}, {"text": {"bytes": list(expected)}}]]
    case = {**model_case(record, runtime_translator(runtime_root)), "continues": True}
    assert compiled_many([case], runtime_root)[0]["verdict"] == "AGREE"
