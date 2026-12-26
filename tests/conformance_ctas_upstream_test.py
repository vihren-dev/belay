"""Reduced SQLite 3.51.0 Tcl cases for resolveMaterializedSource and materializeRun.

The recorder captures table metadata and typed rows with their physical rowids
after each statement. These observations replace Tcl metadata calls, schema
text queries, rowid expressions and checksums. The renderer has separate tests
in Catalog/CanonicalCreateExamples. Each case starts with only its own inputs.
"""

from pathlib import Path

import pytest

from conformance.authored_resolution import profile
from conformance.model_check import compiled_many
from conformance.native_record import record_sql
from conformance.native_replay import model_case
from conformance.sql_text import runtime_translator

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.timeout(30),
              pytest.mark.requires_lean, pytest.mark.requires_native("translation-program", "sqlite3")]

EMPTY = "CREATE TABLE t1(a, b, c);"
"""The untyped source from e_createtable-2.0."""

ROWS = "CREATE TABLE t1(x, y); INSERT INTO t1 VALUES('i','one'),('ii','two'),('iii','three');"
"""The rows of e_createtable-2.4.0, with the three inserts combined."""

WEIRD = """CREATE TABLE weird(desc text, asc text, key int, [14_vac] boolean,
           fuzzy_dog_12 varchar(10), begin blob, end clob);
           INSERT INTO weird VALUES('a','b',9,0,'xyz','hi','y''all');"""
"""The source of table-8.1 exercises keyword names and all but REAL affinity."""

INDEXED = """CREATE TABLE t2(x int, y int, z int);
             CREATE INDEX i2x ON t2(x);
             CREATE INDEX i2y ON t2(y);
             INSERT INTO t2 VALUES(1,2,3),(4,5,6);"""
"""Keep the trans-5.16 seed and use one fixed extra row for the random batch in trans-7.1."""


def compare(runtime: Path, label: str, setup: str, sql: str, *, code: int = 0, verdict: str = "AGREE") -> None:
    """Compare Belay's executions with native SQLite, including the final reply and each snapshot."""
    record = record_sql(setup, sql, name=label, outputs=True, profile=profile(()), run_on=True, counters=True)
    trace = record["trace"]
    assert isinstance(trace, list) and trace and isinstance(trace[-1], dict)
    assert trace[-1]["primaryCode"] == code, trace[-1]
    case = model_case(record, runtime_translator(runtime))
    [answer] = compiled_many([case], runtime)
    assert answer["verdict"] == verdict, (label, answer)


@pytest.mark.parametrize(("number", "setup", "source"), [
    ("2.1.1", EMPTY, "SELECT * FROM t1"),
    ("2.1.2", EMPTY, "SELECT c, b, a FROM t1"),
    ("2.1.3", EMPTY + "CREATE TABLE t2(d, e, f);", "SELECT * FROM t1, t2"),
    ("2.1.4", EMPTY, "SELECT count(*) FROM t1"),
    ("2.1.5", EMPTY, "SELECT count(a) AS a, max(b) FROM t1"),
    ("2.2.1", EMPTY, "SELECT a FROM t1"),
    ("2.2.2", "CREATE TABLE t3(g BIGINT, h VARCHAR(10));", "SELECT * FROM t3"),
    ("2.2.3", "CREATE TABLE t4(i BLOB, j ANYOLDATA);", "SELECT * FROM t4"),
    ("2.2.4", "CREATE TABLE t5(k FLOAT, l INTEGER);", "SELECT * FROM t5"),
])
def test_inferred_columns(runtime_root: Path, number: str, setup: str, source: str) -> None:
    """Belay must infer column names, order and declared types even when the source table is empty."""
    compare(runtime_root, f"e_createtable-{number}", setup, f"CREATE TABLE x1 AS {source};")


@pytest.mark.parametrize(("number", "definition"), [
    (1, "m DEFAULT 10, n DEFAULT 5, PRIMARY KEY(m, n)"),
    (2, "x INTEGER PRIMARY KEY"),
    (3, "o COLLATE nocase DEFAULT 'abc'"),
    (4, "p NOT NULL, q DOUBLE CHECK (q!=0), r STRING UNIQUE"),
])
def test_plain_columns(runtime_root: Path, number: int, definition: str) -> None:
    """Belay must drop the source constraints and defaults in e_createtable-2.3.1 and 2.3.2."""
    source, target = f"t{number + 5}", f"x{number}"
    compare(runtime_root, f"e_createtable-2.3.1.{number}", f"CREATE TABLE {source}({definition});",
            f"CREATE TABLE {target} AS SELECT * FROM {source};"
            f"INSERT INTO {target} DEFAULT VALUES; SELECT * FROM {target};")


@pytest.mark.parametrize(("number", "order"), [(1, ""), (2, " ORDER BY x DESC"), (3, " ORDER BY x ASC")])
def test_rowid_assignment(runtime_root: Path, number: int, order: str) -> None:
    """Belay's new table must contain the same payload at each physical rowid as the native copy."""
    compare(runtime_root, f"e_createtable-2.4.{number}", ROWS, f"CREATE TABLE x{number} AS SELECT * FROM t1{order};")


@pytest.mark.parametrize(("label", "setup", "sql", "code"), [
    ("table-8.1", WEIRD, "CREATE TABLE t2 AS SELECT * FROM weird; SELECT * FROM t2;", 0),
    ("table-8.3", 'CREATE TABLE "t3""xyz"(a,b,c); INSERT INTO [t3"xyz] VALUES(1,2,3);',
     'CREATE TABLE [t4"abc] AS SELECT count(*) as cnt, max(b+c) FROM [t3"xyz]; SELECT * FROM [t4"abc];', 0),
    ("table-8.8", "", "CREATE TABLE t5 AS SELECT * FROM no_such_table;", 1),
])
def test_table_source(runtime_root: Path, label: str, setup: str, sql: str, code: int) -> None:
    """Check Belay's name handling, aggregate column labels and prepare failure on a missing table."""
    compare(runtime_root, label, setup, sql, code=code)


def test_system_table_boundary(runtime_root: Path) -> None:
    """Belay must decline table-19.1's broad sqlite_master copy. The initial catalog here has one table."""
    compare(runtime_root, "table-19.1", EMPTY, "CREATE TABLE t19 AS SELECT * FROM sqlite_master;"
            "SELECT name FROM t19 ORDER BY name;", verdict="MODEL_UNSUPPORTED")


@pytest.mark.parametrize(("label", "index_edits"), [
    ("trans-7.9", ""),
    ("trans-7.11", "DROP INDEX i2x; DROP INDEX i2y; CREATE INDEX i3a ON t3(x);"),
])
def test_rollback(runtime_root: Path, label: str, index_edits: str) -> None:
    """Check Belay's rollback of the copied rows, installation and index edits.

    The native recorder excludes TEMP. Use MAIN as in trans-7.7 and leave
    cross-schema visibility to session tests. Compare the tables directly
    in place of Tcl's md5sum and the generated SQLite catalog checksum.
    """
    compare(runtime_root, label, INDEXED, "BEGIN; CREATE TABLE t3 AS SELECT * FROM t2;"
            f"INSERT INTO t2 SELECT * FROM t3; {index_edits} ROLLBACK; SELECT x,y,z FROM t2 ORDER BY x;")
