"""Single-table queries agree with native SQLite (ADR 0012, slice 1).

Each query is recorded with its outputs by `conformance.native_record.record_sql`,
mapped by the text package's translation, resolved by `Resolution/Select/QueryBody.lean` and
evaluated by `QueryEval.lean`; the compiled runner compares the result rows with
the rules of ADR 0005 (multisets, tie groups) and the database state.
"""

from pathlib import Path

import pytest

from conformance.model_check import compiled
from conformance.native_record import record_sql
from conformance.native_replay import prepare
from conformance.restriction_examples import resolve_example
from conformance.sql_text import runtime_translator

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.requires_lean,
              pytest.mark.requires_native("translation-program", "sqlite3")]
SCHEMA = ("CREATE TABLE t(Abc INTEGER, b TEXT, c); INSERT INTO t VALUES(1,'x',NULL),(2,'y',2.5),"
          "(1,'z','q'),(NULL,'w',X'00'),(3,NULL,1);")
"""A table with NULL, integer, REAL, text and blob values, and a repeated key."""


@pytest.mark.parametrize("query", [
    "SELECT * FROM t;",
    "SELECT b, abc FROM t WHERE abc = 1;",
    "SELECT count(*) FROM t WHERE b IS NULL OR abc > 2;",
    "SELECT abc = 1, b IS NOT NULL, NOT abc < 2 FROM t;",
    "SELECT c FROM t ORDER BY c;",
    "SELECT max(c), min(c), count(c), count(*) FROM t;",
    "SELECT count(*) FROM t WHERE 0 = 1;",
    "SELECT b AS k FROM t ORDER BY k DESC;",
    "SELECT abc, count(*) FROM t GROUP BY abc;",
    "SELECT missing FROM t;",
    "SELECT * FROM t ORDER BY 5;",
    "SELECT count(*) FROM t WHERE count(*) > 1;",
])
def test_query_agrees_with_sqlite(runtime_root: Path, query: str) -> None:
    """The model's result rows, column names and errors agree with the recorded native ones."""
    record = record_sql(SCHEMA, query, name="query", outputs=True)
    case, answer = prepare(record, runtime_translator(runtime_root))
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "AGREE"


def test_wrong_rows_disagree(runtime_root: Path) -> None:
    """A changed native result row makes the case disagree, so the comparison reads the rows."""
    record = record_sql(SCHEMA, "SELECT b FROM t WHERE abc = 1;", name="query", outputs=True)
    record["trace"][0]["rows"][0][0] = {"text": {"bytes": list(b"other")}}
    case, answer = prepare(record, runtime_translator(runtime_root))
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "DISAGREE"


def test_update_filter_reads_unchanged_columns(runtime_root: Path) -> None:
    """Check Belay's writes and reads against SQLite update-11.1 through update-11.4.

    Start with the schema from update-10.1 and the rows from update-10.10. A wrong value in
    the first result must disagree even when the final state matches.
    """
    record = record_sql(
        "CREATE TABLE t1(a INTEGER PRIMARY KEY, b UNIQUE, c, d, e, f, UNIQUE(c,d));"
        "INSERT INTO t1 VALUES(1,2,3,4,13,6),(2,3,4,4,6,7);",
        "UPDATE t1 SET e=e+1 WHERE b IN (SELECT b FROM t1); SELECT b,e FROM t1;"
        "UPDATE t1 SET e=e+1 WHERE a IN (SELECT a FROM t1); SELECT a,e FROM t1;"
        "UPDATE t1 AS xyz SET e=e+1 WHERE xyz.a IN (SELECT a FROM t1); SELECT a,e FROM t1;"
        "UPDATE t1 AS xyz SET e=e+1 WHERE EXISTS(SELECT 1 FROM t1 WHERE t1.a<xyz.a); SELECT a,e FROM t1;",
        name="update-11", outputs=True,
    )
    expected = [[(2, 14), (3, 7)], [(1, 15), (2, 8)], [(1, 16), (2, 9)], [(1, 16), (2, 10)]]
    for index, pairs in zip((1, 3, 5, 7), expected, strict=True):
        assert record["trace"][index]["rows"] == [[{"integer": {"value": n}} for n in pair] for pair in pairs]
    translator = runtime_translator(runtime_root)
    case, answer = prepare(record, translator)
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "AGREE"
    record["trace"][1]["rows"][0][1] = {"integer": {"value": 99}}
    wrong, answer = prepare(record, translator)
    assert wrong is not None, answer
    assert compiled(wrong, runtime_root)["verdict"] == "DISAGREE"


TABLE = "CREATE TABLE t(id INTEGER PRIMARY KEY, a, b);"
"""The write target has a rowid alias and two independent values."""


def test_correlated_update_membership(runtime_root: Path) -> None:
    """Check that Belay distinguishes an outer ID from a source column in a self-read."""
    record = record_sql(
        TABLE + "INSERT INTO t VALUES(2,7,0),(4,7,0),(5,9,0);",
        "UPDATE t SET b=1 WHERE a IN (SELECT a FROM t AS u WHERE u.id<t.id); SELECT id,b FROM t;",
        name="correlated-membership", outputs=True,
    )
    case, answer = prepare(record, runtime_translator(runtime_root))
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "AGREE"


@pytest.mark.parametrize(("schema", "statement"), [
    (TABLE, "UPDATE t SET b=1 WHERE a IN (SELECT b FROM t);"),
    (TABLE, "UPDATE t AS x SET b=1 WHERE x.a IN (SELECT b FROM t);"),
    (TABLE, "UPDATE t AS x SET b=b+1 WHERE EXISTS(SELECT 1 FROM t WHERE t.b<x.b);"),
    (TABLE, "UPDATE t AS x SET b=1 WHERE EXISTS(SELECT 1 FROM t WHERE t.a<x.a LIMIT 1);"),
    (TABLE, "DELETE FROM t AS x WHERE EXISTS(SELECT 1 FROM t WHERE t.a<x.a);"),
    (TABLE, "DELETE FROM t AS x WHERE x.a IN (SELECT a FROM t);"),
    (TABLE, "UPDATE t SET b=1 WHERE a IN (SELECT a FROM t AS u WHERE u.b=t.id);"),
    (TABLE, "UPDATE t SET b=1 WHERE a IN (SELECT a FROM t WHERE b IS NULL);"),
    (TABLE, "UPDATE t SET id=3 WHERE a IN (SELECT a FROM t);"),
    ("CREATE TABLE t(a,b,c AS (b+1));", "UPDATE t SET b=1 WHERE a IN (SELECT c FROM t);"),
    (TABLE + "CREATE TABLE log(x); CREATE TRIGGER tr AFTER UPDATE ON t BEGIN INSERT INTO log VALUES(new.a); END;",
     "UPDATE t SET b=1 WHERE a IN (SELECT a FROM t);"),
    (TABLE, "UPDATE t SET b=1 WHERE a=(SELECT a FROM t);"),
    (TABLE, "UPDATE t SET b=(SELECT count(*) FROM t WHERE b=0);"),
    (TABLE, "UPDATE t SET b=(SELECT count(*) FROM t AS s WHERE s.b<t.id);"),
    (TABLE, "UPDATE t SET b=(SELECT count(*) FROM t AS s WHERE s.a<t.id), a=1;"),
    (TABLE, "UPDATE t SET b=(SELECT count(*) FROM t GROUP BY a);"),
    (TABLE, "UPDATE t SET b=1 WHERE a IN (SELECT a FROM t LIMIT 1);"),
    (TABLE, "UPDATE t SET b=1 WHERE a IN (SELECT a FROM t WHERE a IN (SELECT a FROM t));"),
    (TABLE, "INSERT INTO t(a) VALUES((SELECT a FROM t));"),
    (TABLE, "DELETE FROM t WHERE a IN (SELECT a FROM t);"),
])
def test_unproven_self_reads_stay_restricted(runtime_root: Path, schema: str, statement: str) -> None:
    """Belay's resolver must retain the target-read restriction outside stable UPDATE forms."""
    answer = resolve_example(runtime_root, schema, statement)
    assert answer.get("restriction") == "subquery-reads-target", answer


@pytest.mark.parametrize("expression", ["count(*)", "count(*)+2"])
def test_update_count_reads_cardinality(runtime_root: Path, expression: str) -> None:
    """Compare Belay with SQLite on e_update-1.5.4 using a declared key for the rowid predicate."""
    record = record_sql(
        "CREATE TABLE t2(id INTEGER PRIMARY KEY, a, b, c);"
        "INSERT INTO t2 VALUES(1,1,1,4),(2,1,2,2),(3,1,2,2);",
        f"UPDATE t2 SET b=(SELECT {expression} FROM t2), c=24/3+1 WHERE id=2; SELECT b,c FROM t2 WHERE id=2;",
        name="update-count", outputs=True,
    )
    case, answer = prepare(record, runtime_translator(runtime_root))
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "AGREE"
    record["trace"][1]["rows"][0][0] = {"integer": {"value": 4}}
    wrong, answer = prepare(record, runtime_translator(runtime_root))
    assert wrong is not None, answer
    assert compiled(wrong, runtime_root)["verdict"] == "DISAGREE"


@pytest.mark.parametrize("data", ["", "INSERT INTO t VALUES(9,1,0),(2,1,0),(5,0,0),(7,1,0);"])
def test_correlated_update_count(runtime_root: Path, data: str) -> None:
    """Compare Belay's correlated SET with SQLite on empty and interleaved rows with gaps in their IDs."""
    record = record_sql(
        TABLE + data,
        "UPDATE t SET b=(SELECT count(*)+1 FROM t AS s WHERE s.a=1 AND s.id<t.id) WHERE a=1;"
        "SELECT id,a,b FROM t ORDER BY id;",
        name="correlated-count", outputs=True,
    )
    case, answer = prepare(record, runtime_translator(runtime_root))
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "AGREE"


def test_count_with_unaggregated_cell(runtime_root: Path) -> None:
    """Belay rejects an arbitrary source cell beside COUNT before the update stability check."""
    answer = resolve_example(runtime_root, TABLE, "UPDATE t SET b=(SELECT count(*)+a FROM t);")
    assert answer.get("restriction") == "bare-column", answer


@pytest.mark.parametrize(("statement", "code"), [
    ("DELETE FROM t1 AS a WHERE a.x=1;", 0),
    ("UPDATE t1 AS a SET y=1 WHERE x=1;", 0),
    ("UPDATE t1 AS a SET y=1 WHERE t1.x=1;", 1),
    ('UPDATE t1 AS "A" SET y=a.y+1 WHERE a.x=2 RETURNING t1.y;', 0),
    ("UPDATE t1 AS a SET y=t1.y+1;", 1),
    ("UPDATE t1 AS a SET y=0 RETURNING a.y;", 1),
    ("DELETE FROM t1 AS a WHERE a.x=1 RETURNING t1.x;", 0),
    ("DELETE FROM t1 AS a RETURNING a.x;", 1),
    ("UPDATE t1 AS a SET y=(SELECT y FROM t2 WHERE t2.x=a.x);", 0),
    ("UPDATE t1 AS a SET y=(SELECT a.y FROM t2 AS a WHERE a.x=2);", 0),
    ("DELETE FROM t1 AS a WHERE a.x IN (SELECT x FROM t2 WHERE t2.y>a.y);", 0),
])
def test_write_alias(runtime_root: Path, statement: str, code: int) -> None:
    """Check Belay on wherelimit-0.4, 0.5.1 and 0.5.2, RETURNING and nested name lookup."""
    record = record_sql(
        "CREATE TABLE t1(x,y); INSERT INTO t1 VALUES(1,10),(2,20);"
        "CREATE TABLE t2(x,y); INSERT INTO t2 VALUES(1,11),(2,19);",
        statement, name="write-alias", outputs=True,
    )
    assert record["trace"][0]["primaryCode"] == code
    case, answer = prepare(record, runtime_translator(runtime_root))
    assert case is not None, answer
    assert compiled(case, runtime_root)["verdict"] == "AGREE"
