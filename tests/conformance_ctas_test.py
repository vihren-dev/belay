"""Check resolveCreateTableAs and materializeRun against SQLite 3.51 schema and row observations."""

from pathlib import Path

import pytest

from conformance.authored_resolution import profile
from conformance.model_check import compiled_many
from conformance.native_record import record_sql
from conformance.native_replay import model_case
from conformance.restriction_examples import resolve_example
from conformance.sql_text import runtime_translator

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.timeout(30),
              pytest.mark.requires_lean, pytest.mark.requires_native("translation-program", "sqlite3")]


@pytest.mark.parametrize(("setup", "sql", "code"), [
    ("CREATE TABLE s(ID INTEGER PRIMARY KEY, b BLOB, n NUMERIC, c TEXT COLLATE NOCASE);",
     "CREATE TABLE t AS SELECT *, c COLLATE BINARY, true, 42, 42 AS a FROM s;", 0),
    ("", "CREATE TABLE t AS SELECT 1 AS a,2 AS A,3 AS a,4 AS a,5 AS a;", 0),
    ("", "CREATE TABLE t AS VALUES (1,'a'),(2,'b'),(2,'b');", 0),
    ("", "CREATE TABLE t AS SELECT (SELECT 2) AS x, (1+2) AS y;", 0),
    ("CREATE TABLE s(x TEXT); INSERT INTO s VALUES('b'),('a');",
     "BEGIN; CREATE TABLE t AS SELECT x FROM s ORDER BY x; ROLLBACK;", 0),
    ("CREATE TABLE t(a);", "CREATE TABLE IF NOT EXISTS t AS SELECT * FROM absent;", 0),
    ("CREATE TABLE t(a);", "CREATE TABLE IF NOT EXISTS t AS SELECT 1 & 2;", 0),
    ("CREATE TABLE t(a);", "CREATE TABLE t AS SELECT * FROM absent;", 1),
    ("", "CREATE TABLE t AS SELECT * FROM t;", 1),
    ("CREATE TABLE s(x INTEGER); INSERT INTO s VALUES (1),(-9223372036854775808);",
     "CREATE TABLE t AS SELECT abs(x) AS a FROM s;", 1),
    ("", "CREATE TABLE t AS SELECT CAST(1 AS INT) AS x UNION ALL SELECT CAST(2 AS REAL);", 0),
])
def test_installation(runtime_root: Path, setup: str, sql: str, code: int) -> None:
    """Compare native catalog, rowids, typed cells, errors and transaction state at every boundary."""
    record = record_sql(setup, sql, name="create-as", outputs=True, profile=profile(()), run_on=True, counters=True)
    trace = record["trace"]
    assert isinstance(trace, list) and trace and isinstance(trace[-1], dict)
    assert trace[-1]["primaryCode"] == code
    case = model_case(record, runtime_translator(runtime_root))
    [answer] = compiled_many([case], runtime_root)
    assert answer["verdict"] == "AGREE", answer


@pytest.mark.parametrize("indexed", [False, True])
def test_copy_tie_before_limit(runtime_root: Path, indexed: bool) -> None:
    """Compare complete histories via the all-executions classifier.

    The continuing recorder rejects limited write sources because it cannot observe their ties.
    With every statement successful the two termination contracts coincide.
    """
    setup = "CREATE TABLE s(x INT,k INT); INSERT INTO s VALUES (10,0),(20,0);"
    if indexed:
        setup += "CREATE INDEX ix ON s(k,x DESC);"
    sql = "CREATE TABLE t AS SELECT x FROM s ORDER BY k LIMIT 1; SELECT x FROM t;"
    record = record_sql(setup, sql, name="create-tie")
    trace = record["trace"]
    assert isinstance(trace, list) and len(trace) == 2 and isinstance(trace[1], dict)
    assert all(isinstance(step, dict) and step["primaryCode"] == 0 for step in trace)
    assert trace[1]["rows"] == [[{"integer": {"value": 20 if indexed else 10}}]]
    case = {**model_case(record, runtime_translator(runtime_root)), "continues": True}
    [answer] = compiled_many([case], runtime_root)
    assert answer["verdict"] == "AGREE", answer


def test_unindexed_copy_orders(runtime_root: Path) -> None:
    """Belay must admit both observed assignments without inventing an index on the source.

    SQLite's test pragma varies visitation order. Both plans execute the same CTAS over
    the same three rows. The pragma does not appear in the model inputs.
    The measured recorder excludes this pragma. All statements succeed, so the same
    complete history is valid under the continuing classifier.
    """
    sql = "CREATE TABLE t AS SELECT * FROM s;"
    setup = "CREATE TABLE s(x); INSERT INTO s VALUES (1),(2),(3);"
    cases = []
    for reverse in (0, 1):
        record = record_sql(setup + f" PRAGMA reverse_unordered_selects={reverse};",
                            sql, name="create-free", outputs=True)
        trace = record["trace"]
        assert isinstance(trace, list) and len(trace) == 1
        assert isinstance(trace[0], dict) and trace[0]["primaryCode"] == 0
        cases.append({**model_case(record, runtime_translator(runtime_root)), "continues": True})
    assert cases[0]["initial"] == cases[1]["initial"]
    assert cases[0]["nativeTrace"] != cases[1]["nativeTrace"]
    answers = compiled_many(cases, runtime_root)
    assert [answer["verdict"] for answer in answers] == ["AGREE", "AGREE"]


@pytest.mark.parametrize("setup,sql,expected", [
    ("CREATE TABLE t(a); INSERT INTO t VALUES (99),(100);",
     "SELECT a AS oid FROM t WHERE oid=1;", [[99]]),
    ("CREATE TABLE t(a); INSERT INTO t VALUES (99),(100); DELETE FROM t WHERE a=99;",
     "SELECT t.*, t.ROWID, t.oid, t._rowid_ FROM t;", [[100, 2, 2, 2]]),
    ("CREATE TABLE t(id INTEGER PRIMARY KEY,a); INSERT INTO t VALUES (-3,12);",
     "SELECT rowid,oid,_rowid_,id FROM t WHERE t.rowid=-3;", [[-3, -3, -3, -3]]),
    ("", "CREATE TABLE q AS SELECT 77 AS value,44 AS a; "
     "SELECT q.*,q.oid,q._rowid_,q.rowid FROM q WHERE oid=1;", [[77, 44, 1, 1, 1]]),
])
def test_rowid_projection(runtime_root: Path, setup: str, sql: str, expected: list[list[int]]) -> None:
    """Check QuerySource.join on physical keys, star width and aliases against SQLite."""
    record = record_sql(setup, sql, name="read-rowid", outputs=True, profile=profile(()), run_on=True)
    trace = record["trace"]
    assert isinstance(trace, list) and trace and isinstance(trace[-1], dict)
    assert trace[-1]["rows"] == [[{"integer": {"value": value}} for value in row] for row in expected]
    [answer] = compiled_many([model_case(record, runtime_translator(runtime_root))], runtime_root)
    assert answer["verdict"] == "AGREE", answer


def test_unadmitted_rowid_column(runtime_root: Path) -> None:
    """resolveMaterializedSource must refuse a declared key name outside CatalogTable.supported."""
    result = resolve_example(runtime_root, "CREATE TABLE s(x);", "CREATE TABLE q AS SELECT 77 AS rowid,44 AS a;")
    assert result.get("restriction") == "materialization", result
