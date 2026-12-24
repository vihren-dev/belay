"""DROP COLUMN on a parent table can change both sides of a foreign key."""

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

DROP = "ALTER TABLE p DROP COLUMN extra;"
FAMILY = ("CREATE TABLE p(extra, k INTEGER PRIMARY KEY);"
          "CREATE TABLE c(x REFERENCES p ON UPDATE CASCADE ON DELETE SET NULL);"
          "INSERT INTO p VALUES(99,1); INSERT INTO c VALUES(1);")
MISMATCH = 'foreign key mismatch - "c" referencing "p"'

CASES: list[tuple[str, str, str, bool, list[str]]] = [
    ("rowid", FAMILY, DROP + "UPDATE p SET k=2; SELECT * FROM c; DELETE FROM p; SELECT * FROM c;", True, []),
    ("rollback", FAMILY, "BEGIN;" + DROP + "UPDATE p SET k=2; ROLLBACK;"
     "SELECT * FROM p; UPDATE p SET k=3; SELECT * FROM c;", True, []),
    ("disabled", FAMILY, DROP + "DELETE FROM p; SELECT * FROM c; PRAGMA foreign_key_check;", False, []),
    ("self",
     "CREATE TABLE p(extra,k INTEGER PRIMARY KEY,x REFERENCES p(k) ON UPDATE CASCADE);"
     "INSERT INTO p VALUES(99,1,NULL),(98,2,1);",
     DROP + "UPDATE p SET k=3 WHERE k=1; SELECT * FROM p ORDER BY k; PRAGMA foreign_key_check;", True, []),
    ("implicit-composite",
     "CREATE TABLE p(a INTEGER,extra,b TEXT COLLATE NOCASE,PRIMARY KEY(a,b));"
     "CREATE TABLE c(x TEXT,y TEXT,FOREIGN KEY(x,y) REFERENCES p ON DELETE CASCADE);"
     "INSERT INTO p VALUES(1,99,'A');",
     DROP + "INSERT INTO c VALUES('1','a'); DELETE FROM p; SELECT * FROM c;", True, []),
    ("index-permutation",
     "CREATE TABLE p(extra,a INTEGER,b TEXT COLLATE NOCASE); CREATE UNIQUE INDEX pk ON p(b,a);"
     "CREATE TABLE c(x,y,FOREIGN KEY(x,y) REFERENCES p(a,b) ON UPDATE CASCADE);"
     "INSERT INTO p VALUES(99,1,'A');",
     DROP + "INSERT INTO c VALUES(1,'a'); UPDATE p SET a=2; SELECT * FROM c;", True, []),
    ("index-blocks-drop",
     "CREATE TABLE p(extra,k); CREATE UNIQUE INDEX pk ON p(extra);"
     "CREATE TABLE c(x REFERENCES p(extra)); INSERT INTO p VALUES(1,2);",
     DROP + "INSERT INTO c VALUES(1); SELECT * FROM p;", True,
     ["error in index pk after drop column: no such column: extra"]),
    ("mismatch",
     "CREATE TABLE p(extra,k INTEGER PRIMARY KEY); CREATE TABLE c(x REFERENCES p(extra));",
     DROP + "INSERT INTO c VALUES(1);", True, [MISMATCH]),
    ("wrong-collation",
     "CREATE TABLE p(extra,k TEXT); CREATE UNIQUE INDEX pk ON p(k COLLATE NOCASE);"
     "CREATE TABLE c(x REFERENCES p(k));",
     DROP + "INSERT INTO c VALUES('a');", True, [MISMATCH]),
    ("missing",
     "CREATE TABLE p(extra,k INTEGER PRIMARY KEY,x REFERENCES absent); CREATE TABLE c(x REFERENCES p);",
     DROP + "INSERT INTO p VALUES(1,2);", True, ["no such table: main.absent"]),
    ("restrict",
     "CREATE TABLE p(extra,k TEXT UNIQUE); CREATE TABLE c(x REFERENCES p(k) ON DELETE RESTRICT);"
     "INSERT INTO p VALUES(99,'a'); INSERT INTO c VALUES('a');",
     DROP + "DELETE FROM p; SELECT * FROM p;", True, ["FOREIGN KEY constraint failed"]),
]
"""Each case checks a post-edit read or write, including a failed edit followed by a valid write."""


def test_drop_parent_matches_native(runtime_root: Path) -> None:
    """Check that the model preserves key selection, actions and errors when a parent column moves."""
    translator = runtime_translator(runtime_root)
    base = profile(())
    prepared = []
    for name, setup, sql, enabled, errors in CASES:
        record = record_sql(setup, sql, name=f"drop-parent-{name}", outputs=True, run_on=True,
                            profile=replace(base, foreign_keys=enabled))
        assert [event["error"] for event in record["trace"] if event["primaryCode"]] == errors, name
        case, error = prepare(record, translator)
        assert case is not None, (name, error)
        prepared.append(case)
    for (name, *_), answer in zip(CASES, compiled_many(prepared, runtime_root), strict=True):
        assert answer["verdict"] == "AGREE", (name, answer)
