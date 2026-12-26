"""Differential checks of ADD COLUMN resolution, row extension and recovery against SQLite 3.51."""

from dataclasses import replace
from pathlib import Path

import pytest

from conformance.authored_resolution import profile
from conformance.model_check import compiled_many
from conformance.native_record import record_sql
from conformance.native_replay import prepare
from conformance.sql_text import runtime_translator

pytestmark = [pytest.mark.integration, pytest.mark.conformance,
              pytest.mark.requires_native("translation-program", "sqlite3")]

EMPTY = "CREATE TABLE t(a INTEGER);"
ROWS = EMPTY + "INSERT INTO t VALUES(1),(NULL),(3);"
STRICT = "CREATE TABLE t(a INTEGER) STRICT; INSERT INTO t VALUES(1);"
CHILD = "CREATE TABLE p(k INTEGER PRIMARY KEY); INSERT INTO p VALUES(1);" + ROWS


def migrations() -> list[tuple[str, str, str, bool, list[str]]]:
    """Name, setup, migration, FK enforcement and expected errors in observation order."""
    cases = [
        ("dependencies", ROWS,
         "ALTER TABLE t ADD b TEXT GENERATED ALWAYS AS (a*2) VIRTUAL;"
         "ALTER TABLE t ADD c INTEGER AS (b+1) CHECK(c>0);"
         "SELECT * FROM t; UPDATE t SET a=4 WHERE a=1; INSERT INTO t VALUES(5); SELECT * FROM t;",
         False, []),
        ("stored", EMPTY,
         "ALTER TABLE t ADD b INTEGER AS (a+1) STORED NOT NULL;"
         "INSERT INTO t VALUES(2); UPDATE t SET a=4; SELECT * FROM t;", False, []),
        ("index", ROWS,
         "ALTER TABLE t ADD b AS (a+1); CREATE UNIQUE INDEX ix ON t(b);"
         "UPDATE t SET a=3 WHERE a=1; SELECT * FROM t;", False, ["UNIQUE constraint failed: t.b"]),
        ("strict-affinity", STRICT, "ALTER TABLE t ADD b INTEGER AS ('2'); SELECT * FROM t;", False, []),
        ("rollback", ROWS,
         "BEGIN; ALTER TABLE t ADD b AS (a); UPDATE t SET a=4; ROLLBACK;"
         "ALTER TABLE t ADD b AS (a+2); SELECT * FROM t;", False, []),
    ]
    for enforced in (False, True):
        # Old rows with no parent survive ADD. New rows observe the connection's FK setting.
        cases.append((f"fk-{enforced}", CHILD,
                      "ALTER TABLE t ADD b INTEGER AS (a) REFERENCES p(k);"
                      "INSERT INTO t VALUES(2); SELECT * FROM t;", enforced,
                      ["FOREIGN KEY constraint failed"] if enforced else []))
    # alter3-9.5..7 exercise row order. The same row can also violate both constraints.
    for name, setup, definition, error in [
        ("scan-order", "CREATE TABLE t(k INTEGER PRIMARY KEY,a); INSERT INTO t VALUES(3,NULL),(1,1);",
         "AS (a) NOT NULL CHECK(k!=1)", "CHECK constraint failed"),
        ("null", ROWS, "AS (a+1) NOT NULL", "NOT NULL constraint failed"),
        ("first-check", ROWS, "AS (a+1) NOT NULL CHECK(a!=1)", "CHECK constraint failed"),
        ("first-null", ROWS, "AS (a+1) NOT NULL CHECK(a!=3)", "NOT NULL constraint failed"),
        ("same-row", ROWS, "AS (NULL) NOT NULL CHECK(a!=1)", "NOT NULL constraint failed"),
        ("strict-type", STRICT, "INTEGER AS ('x') CHECK(a>1)", "constraint failed"),
        ("stored-populated", ROWS, "AS (a+1) STORED NOT NULL", "cannot add a STORED column"),
        ("default", ROWS, "AS (a) DEFAULT 2", "cannot use DEFAULT on a generated column"),
        ("primary", ROWS, "AS (a) PRIMARY KEY", "generated columns cannot be part of the PRIMARY KEY"),
        ("unique", ROWS, "AS (a) UNIQUE", "Cannot add a UNIQUE column"),
        ("unknown-stored", ROWS, "AS (x) STORED", "cannot add a STORED column"),
        ("unknown-check", ROWS, "AS (x) NOT NULL", "error in table t after add column: no such column: x"),
        ("unknown", ROWS, "AS (x)", "error in table t after add column: no such column: x"),
    ]:
        # Reuse the column name after failure so a leaked catalog change affects the next event.
        cases.append((name, setup, f"ALTER TABLE t ADD b {definition};"
                      "ALTER TABLE t ADD b INTEGER DEFAULT 7; SELECT * FROM t;", False, [error]))
    return cases


def test_add_generated_matches_native(runtime_root: Path) -> None:
    """Check the compiled model's schema, values and errors even on statements after failed ADD."""
    translator = runtime_translator(runtime_root)
    base = profile(())
    prepared = []
    cases = migrations()
    for name, setup, sql, enforced, errors in cases:
        record = record_sql(setup, sql, name=f"add-generated-{name}", outputs=True, run_on=True,
                            profile=replace(base, foreign_keys=enforced))
        assert [event["error"] for event in record["trace"] if event["primaryCode"]] == errors, name
        case, error = prepare(record, translator)
        assert case is not None, (name, error)
        prepared.append(case)
    for (name, *_), answer in zip(cases, compiled_many(prepared, runtime_root), strict=True):
        assert answer["verdict"] == "AGREE", (name, answer)
