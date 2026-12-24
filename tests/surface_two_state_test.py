"""Native SQLite checks current MAIN and TEMP reads and serves as the oracle for `Script.observeTwoState`, the read-only observation of a query over
the current database and a fixed initial database named `before` (ADR 0017, S6)."""

import json
from pathlib import Path
import shutil

import pytest

from tests.runtime_support import run_command
from tests.surface_support import fixture_file, surface_command
from tests.two_state_support import INT, NATIVE_SECONDS, example, expectation, gather, lean, native, setup

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler"),
              pytest.mark.requires_native("sqlite3")]


def test_observation_agrees_with_native_sqlite(runtime_root: Path, tmp_path: Path) -> None:
    """The observation gives the rows, the column names and the error codes that SQLite gives with
    the initial copy attached as `before`, over a sequence of changes of the current database, and a
    read of the current rows for an initial source fails the same check (code under test:
    `Script.observeTwoState` and the two-state resolver)."""
    sqlite = shutil.which("sqlite3")
    assert sqlite is not None
    version = run_command([sqlite, "-version"], cwd=tmp_path, timeout=NATIVE_SECONDS)
    assert version.stdout.startswith("3.51.0 "), version.diagnostic()
    examples, firsts = gather(sqlite, tmp_path)
    result = lean(runtime_root, tmp_path, "Agree", examples)
    assert result.returncode == 0, result.diagnostic()
    case, query, current, answer = firsts[0]
    mutated = lean(runtime_root, tmp_path, "Mutated", example(query, case.initial, current, answer, swapped=True))
    assert mutated.returncode != 0, "The mutation that reads current rows for an initial source was not detected"


def test_writes_and_attachments_are_refused(runtime_root: Path, tmp_path: Path) -> None:
    """A write is not observed, an ATTACH statement does not translate, the ordinary run refuses qualifiers
    instead of reading the current table, and an unknown schema fails lookup on a session (code under
    test: `Script.observeTwoState`, `Script.runOn` and the translation of schema names)."""
    def refused(script: str) -> str:
        """A Lean example that the observation of the script is `unmodeled`, checked by the kernel."""
        return (f'example : (match {script}.observeTwoState (db! r#"{INT}"#).raw ((db! r#"{INT}"#).raw.connection) with '
                "| .unmodeled _ => true | _ => false) = true := by decide +kernel\n")

    text = refused('(sql r#"INSERT INTO t VALUES(1)"#)') + refused('(sql r#"SELECT a FROM t; SELECT a FROM t"#)')
    for schema in ("before", "main", "temp"):
        text += (f'example : (match ((db! r#"{INT}"#).raw.run (sql r#"SELECT a FROM {schema}.t"#)).outputs with '
                 '| [.unmodeled _] => true | _ => false) = true := by decide +kernel\n')
    result = lean(runtime_root, tmp_path, "Refused", text)
    assert result.returncode == 0, result.diagnostic()
    attach = lean(runtime_root, tmp_path, "Attach", "example := sql r#\"ATTACH 'x.db' AS before\"#\n")
    assert attach.returncode != 0, attach.diagnostic()
    unknown = lean(runtime_root, tmp_path, "Schema",
                   f'example : (sql r#"SELECT a FROM aux.t"#).observeSchemas '
                   f'((db! r#"{INT}"#).withTemp Database.empty) = .error 1 := by decide +kernel\n')
    assert unknown.returncode == 0, unknown.diagnostic()


def test_modeled_write_between_observations(runtime_root: Path, tmp_path: Path) -> None:
    """After a modeled write on the connection, `before.t` still gives the initial rows and `t` gives the
    rows with the write, and a second observation repeats the first, as native SQLite with the initial
    copy attached gives them (code under test: `Script.observeTwoState` on the connection that
    `Database.Raw.run` returns)."""
    sqlite = shutil.which("sqlite3")
    assert sqlite is not None
    initial, write = INT + "INSERT INTO t VALUES(1),(2);", "INSERT INTO t VALUES(3)"
    setup(sqlite, tmp_path, tmp_path / "initial.db", initial)
    shutil.copy(tmp_path / "initial.db", tmp_path / "copy.db")
    shutil.copy(tmp_path / "initial.db", tmp_path / "current.db")
    setup(sqlite, tmp_path, tmp_path / "current.db", write)
    text = f'def initial : Database.Raw := (db! r#"{initial}"#).raw\n'
    text += f'def written : Connection := (initial.run (sql r#"{write}"#)).connection\n'
    for query in ("SELECT a FROM before.t ORDER BY a", "SELECT a FROM t ORDER BY a"):
        outputs, _ = expectation(query, native(sqlite, tmp_path, tmp_path / "current.db", tmp_path / "copy.db", query))
        text += f'example : (sql r#"{query}"#).observeTwoState initial written = {outputs} := by decide +kernel\n'
        text += f'example : (sql r#"{query}"#).observeTwoState initial written = ' \
                f'(sql r#"{query}"#).observeTwoState initial written := rfl\n'
    result = lean(runtime_root, tmp_path, "Written", text)
    assert result.returncode == 0, result.diagnostic()


PUBLIC_THEOREMS = [
    "Belay.Sqlite.Model.observeTwoState_ordinary", "Belay.Sqlite.Model.observeTwoState_unqualified_irrelevant",
    "Belay.Sqlite.Model.observeTwoState_initial_irrelevant", "Belay.Sqlite.Model.resolveTwoState_ordinary",
    "Belay.Sqlite.Model.resolvedStepOutput_initial_irrelevant", "Belay.Sqlite.Model.possibleOutput_initial_irrelevant",
    "Belay.Sqlite.Model.Resolved.Query.possibleOn_current_irrelevant",
    "Belay.Sqlite.Model.Resolved.Query.possibleOn_agrees",
    "Belay.Sqlite.Model.Resolved.subqueryContext_agrees",
    "Belay.Sqlite.Model.Resolved.Query.Agrees.of_noInitial",
    "Belay.Sqlite.Model.Resolved.Query.Agrees.of_noCurrent",
    "Belay.Sqlite.Script.observeTwoState_ordinary", "Belay.Sqlite.Script.observeTwoState_single"]
"""The observation guarantees, generic source proof and independent origin adapters."""
FORBIDDEN_AXIOM_TERMS = ("sorryAx", "ofReduceBool", "_native")
"""The axioms and kernel extensions that a proof of these theorems must not use."""


def test_two_state_theorems_use_no_forbidden_axioms(runtime_root: Path, tmp_path: Path) -> None:
    """The proofs of the conservative-extension and independence theorems of the two-state observation
    depend on no `sorryAx`, `Lean.ofReduceBool` or native code (code under test: the Lean proofs of
    the two-state modules)."""
    result = lean(runtime_root, tmp_path, "Axioms", "".join(f"#print axioms {name}\n" for name in PUBLIC_THEOREMS))
    assert result.returncode == 0, result.diagnostic()
    assert result.stdout.count("depends on axioms") + result.stdout.count("does not depend on any axioms") == \
        len(PUBLIC_THEOREMS), result.stdout
    assert all(term not in result.stdout for term in FORBIDDEN_AXIOM_TERMS), result.stdout


def test_source_agreement_contract(runtime_root: Path, tmp_path: Path) -> None:
    """SourceAgreement keeps absence, shape and pragma observations, and its context law
    accepts arbitrary nesting depth independently of the query-list length."""
    result = run_command(surface_command(runtime_root, fixture_file("SourceAgreement.lean"), tmp_path),
                         cwd=tmp_path, timeout=600)
    assert result.returncode == 0, result.diagnostic()


def test_current_schema_reads_against_sqlite(runtime_root: Path, tmp_path: Path) -> None:
    """Check Script.observeSchemas on differently shaped tables with the same name.
    Use a real TEMP table, retaining its connection for each setup and observation."""
    sqlite = shutil.which("sqlite3")
    assert sqlite is not None
    main = INT + "INSERT INTO t VALUES (1),(2); CREATE TABLE persistent(x);"
    temp = "CREATE TABLE t(b INTEGER); INSERT INTO t VALUES (2),(3); CREATE TABLE scratch(x);"
    setup_sql = main + temp.replace("CREATE TABLE", "CREATE TEMP TABLE")
    source = f'def session := (db! r#"{main}"#).withTemp (db! r#"{temp}"#)\n'
    errors = {
        "SELECT a FROM t": "no such column",
        "SELECT name FROM main.sqlite_temp_master WHERE type='table'": "no such table",
        "SELECT name FROM main.sqlite_temp_schema WHERE type='table'": "no such table",
        "SELECT seq FROM temp.sqlite_sequence": "no such table",
    }
    aliases = ("sqlite_master", "sqlite_schema", "main.sqlite_schema", "main.sqlite_master", "temp.sqlite_master",
               "TeMp.sqlite_schema", "sqlite_temp_master", "sqlite_temp_schema", "temp.sqlite_temp_schema",
               "temp.sqlite_temp_master")
    for query in (
        "SELECT m.a, s.b FROM main.t m LEFT JOIN temp.t s ON m.a = s.b ORDER BY m.a",
        "SELECT count(*) FROM t p JOIN TeMp.t q ON p.b < q.b",
        "SELECT b FROM t ORDER BY b",
        *(f"SELECT name FROM {alias} WHERE type='table'" for alias in aliases),
        *errors,
    ):
        result = run_command([sqlite, "-batch", "-json", ":memory:", setup_sql + query],
                             cwd=tmp_path, timeout=NATIVE_SECONDS)
        answer: list[object]
        if query in errors:
            assert result.returncode == 1 and errors[query] in result.stderr, result.diagnostic()
            answer = ["error", result.returncode]
        else:
            assert result.returncode == 0, result.diagnostic()
            rows = json.loads(result.stdout)
            answer = [list(rows[0]), [list(row.values()) for row in rows]]
        output, _ = expectation(query, answer)
        source += f'example : (sql r#"{query}"#).observeSchemas session = {output} := by decide +kernel\n'
    checked = lean(runtime_root, tmp_path, "SchemaAgreement", source)
    assert checked.returncode == 0, checked.diagnostic()


def test_session_ddl_and_cross_schema_writes(runtime_root: Path, tmp_path: Path) -> None:
    """Compare final rows and every write count on a single connection, including equal positions
    in MAIN and TEMP, index ownership, a persistent view and a shadowed CTE source."""
    sqlite = shutil.which("sqlite3")
    assert sqlite is not None
    source = "def start := Database.empty.withTemp Database.empty\n"
    base = "CREATE TABLE t(x); INSERT INTO t VALUES(11); CREATE TEMP TABLE t(x); "
    cases = (
        ("INSERT INTO temp.t SELECT x FROM main.t; UPDATE t SET x=x+1; ",
         [1, 1], "SELECT m.x AS a, s.x AS b FROM main.t m, temp.t s"),
        ("INSERT INTO t VALUES(22); DELETE FROM main.t WHERE x IN (SELECT x FROM temp.t); ",
         [1, 0], "SELECT main.m.x AS a, temp.s.x AS b FROM main.t m, t s"),
        ("CREATE VIEW v AS SELECT x FROM main.t; INSERT INTO t SELECT * FROM v; ",
         [0, 1], "SELECT x FROM temp.t"),
        ("CREATE INDEX i ON t(x); CREATE INDEX main.i ON t(x); DROP INDEX i; ",
         [0, 0, 0], "SELECT x FROM main.t"),
        ("INSERT INTO t VALUES(22); ",
         [1], "WITH t AS (SELECT 33 AS x) SELECT t.x AS a, s.x AS b FROM t, temp.t s"),
        ("CREATE TEMP TABLE log(id INTEGER PRIMARY KEY AUTOINCREMENT); INSERT INTO log DEFAULT VALUES; ",
         [0, 1], "SELECT seq FROM temp.sqlite_sequence WHERE name='log'"),
        ("CREATE TABLE log(id INTEGER PRIMARY KEY AUTOINCREMENT); INSERT INTO log VALUES(3); "
         "CREATE TEMP TABLE log(id INTEGER PRIMARY KEY AUTOINCREMENT); INSERT INTO log VALUES(7); ",
         [0, 1, 0, 1], "SELECT m.seq AS a, s.seq AS b, d.seq AS c "
         "FROM main.sqlite_sequence m, temp.sqlite_sequence s, sqlite_sequence d"),
        ("CREATE TEMP TABLE log(id INTEGER PRIMARY KEY AUTOINCREMENT); ",
         [0], "SELECT name FROM sqlite_temp_schema WHERE type='table'"),
    )
    for writes, counts, query in cases:
        sql = base + writes + query
        native_result = run_command([sqlite, "-batch", "-json", ":memory:", sql],
                                    cwd=tmp_path, timeout=NATIVE_SECONDS)
        assert native_result.returncode == 0, native_result.diagnostic()
        rows = json.loads(native_result.stdout)
        output, _ = expectation(query, [list(rows[0]), [list(row.values()) for row in rows]])
        expected = ", ".join([*(f".done {n}" for n in [0, 1, 0, *counts]), output])
        source += f'example : ((sql r#"{sql}"#).runSession start).outputs = [{expected}] := by decide +kernel\n'
    checked = lean(runtime_root, tmp_path, "SchemaWrites", source)
    assert checked.returncode == 0, checked.diagnostic()
