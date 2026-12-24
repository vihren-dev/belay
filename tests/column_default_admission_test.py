"""Replay literal catalog defaults through SQL parsing, INSERT, output comparison and kernel proofs."""

from copy import deepcopy
from pathlib import Path

import pytest

from conformance.authored_queries import QueryCase, records
from conformance.model_check import compiled_many, prove, prove_all
from conformance.native_replay import prepare
from conformance.sql_text import runtime_translator

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.kernel,
              pytest.mark.requires_lean, pytest.mark.requires_native("translation-program", "sqlite3")]

LITERALS = ["NULL", "7", "1.5", "'7'", "'λ'", "X'00ff'", "-9223372036854775808", "TRUE", '"true"', "x'00FF'", "- 7", "[true]", "`true`"]
"""Default syntax covers each storage class, a signed boundary and quoted boolean spelling."""


AFFINITIES = ["INTEGER", "NUMERIC", "REAL", "TEXT", "BLOB"]
"""Each affinity of a column with a default; one test covers all of them, so that the cases
share one classification and the proofs run in parallel batches."""


def default_cases(affinity: str) -> list[QueryCase]:
    """The cases of catalog defaults of one affinity."""
    cases = [QueryCase(f"default-{affinity}-{index}",
        f"CREATE TABLE t(id BLOB, added {affinity} DEFAULT {literal});",
        "INSERT INTO t(id) VALUES(7),(8) RETURNING *;", (), ("default", "omitted", affinity))
        for index, literal in enumerate(LITERALS)]
    cases.extend([
        QueryCase(f"nonnull-{affinity}", f"CREATE TABLE t(id BLOB, added {affinity} NOT NULL DEFAULT 7);",
                  "INSERT INTO t(id) VALUES(7) RETURNING *;", (), ("default", "not-null")),
        QueryCase(f"null-failure-{affinity}", f"CREATE TABLE t(id BLOB, added {affinity} NOT NULL DEFAULT NULL);",
                  "INSERT INTO t(id) VALUES(7) RETURNING *;", (), ("default", "not-null", "failure")),
        QueryCase(f"explicit-{affinity}", f"CREATE TABLE t(id BLOB, added {affinity} DEFAULT 7);",
                  "INSERT INTO t(id,added) VALUES(7,NULL) RETURNING *;", (), ("default", "explicit")),
        QueryCase(f"hex-error-{affinity}", f"CREATE TABLE t(id BLOB, added {affinity} DEFAULT 0x1ffffffffffffffff);",
                  "INSERT INTO t(id) VALUES(7);", (), ("default", "prepare-error")),
    ])
    return cases


def test_literal_catalog_defaults(runtime_root: Path, tmp_path: Path) -> None:
    """Catalog admission and INSERT agree with native rows, affinity conversions and NOT NULL
    failures for each affinity. The mixed table checks DEFAULT VALUES with and without
    parentheses in SQLite's istrue-500. The istrue-510 case reads both negated defaults after INSERT.
    The scalar case combines default-3.2 and e_createtable-3.3.1 with CASE and a safe call."""
    cases = [case for affinity in AFFINITIES for case in default_cases(affinity)]
    cases.append(QueryCase("parenthesized-literals",
        "CREATE TABLE t(a INTEGER PRIMARY KEY, b BOOLEAN DEFAULT true, c BOOLEAN DEFAULT(true), "
        "d BOOLEAN DEFAULT false, e BOOLEAN DEFAULT(false), n INTEGER DEFAULT (42), s TEXT DEFAULT ('hello'));",
        "INSERT INTO t DEFAULT VALUES RETURNING *;", (), ("default", "parenthesized")))
    cases.append(QueryCase("istrue-510",
        "CREATE TABLE t2(a INTEGER PRIMARY KEY, b BOOLEAN DEFAULT(not true), c BOOLEAN DEFAULT(not false));",
        "INSERT INTO t2(a) VALUES(99); SELECT * FROM t2;", (), ("default", "omitted", "not")))
    cases.append(QueryCase("scalar-defaults",
        "CREATE TABLE t(a INTEGER DEFAULT (3600*12), b TEXT DEFAULT (substr('abcd',0,2)||'cd'), "
        "c DEFAULT (CASE WHEN 1 THEN 42 ELSE 0 END), d DEFAULT (abs(-3)));",
        "INSERT INTO t DEFAULT VALUES RETURNING *;", (), ("default", "expression")))
    translator = runtime_translator(runtime_root)
    prepared = []
    for record in records(cases, part="column-defaults"):
        case, error = prepare(record, translator)
        assert case is not None, (record["name"], error)
        prepared.append(case)
    answers = compiled_many(prepared, runtime_root, emit_lean=True)
    assert len(answers) == len(cases)
    for index, answer in enumerate(answers):
        assert answer["verdict"] == "AGREE", (cases[index].name, answer)
    prove_all([answer["caseLean"] for answer in answers], runtime_root, tmp_path, cases=prepared, name="Default")


def test_changed_default_spelling_is_detected(runtime_root: Path, tmp_path: Path) -> None:
    """The catalog comparison detects changed default text even when decoded blob bytes are equal."""
    definition = QueryCase("default-spelling-mutation", "CREATE TABLE t(v BLOB DEFAULT X'00ff');",
                           "SELECT v FROM t;", (), ("default", "mutation"))
    record = next(iter(records([definition], part="column-defaults")))
    case, error = prepare(record, runtime_translator(runtime_root))
    assert case is not None, error
    changed = deepcopy(case)
    changed["schema"][0]["createTable"]["columns"][0]["constraints"][0]["default"]["sourceText"] = "x'00FF'"
    original, mutated = compiled_many([case, changed], runtime_root, emit_lean=True)
    assert original["verdict"] == "AGREE", original
    assert mutated["verdict"] == "DISAGREE", mutated
    prove(mutated["caseLean"], runtime_root, tmp_path / "ChangedDefault.lean", case=changed, expected=False)
