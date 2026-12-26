"""Check Belay.Sqlite.Translation statement JSON, lexical decoding and refusal ranges.
`tests/surface/Frontend/Tests/TranslationChecks.lean` checks the range that a Lean node path selects and the
lexical helpers.
"""

from collections.abc import Callable

import pytest

from belay.sqlite.errors import SqlError
from conformance.sql_text import Translation

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_native]


def mapped(parse_sql: Callable[..., Translation], sql: str) -> list[object]:
    """Return the syntax JSON of every statement of the SQL."""
    return [item.value for item in parse_sql(sql).statements()]


def column(name: str, declared: str | None, constraints: list[object] | None = None) -> dict[str, object]:
    """The JSON of one column definition."""
    return {"name": name, "declaredType": declared, "constraints": constraints or []}


def test_automatic_key_flags(parse_sql: Callable[..., Translation]) -> None:
    """The translator retains explicit AUTOINCREMENT on both primary-key forms."""
    sql = ("CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT);"
           "CREATE TABLE u(id INTEGER, PRIMARY KEY(id AUTOINCREMENT));")
    inline = {"primaryKey": {"descending": False, "algorithm": None, "autoIncrement": True}}
    separate = {"primaryKey": {"columns": ["id"], "algorithm": None, "autoIncrement": True}}
    assert mapped(parse_sql, sql) == [
        {"createTable": {"name": "t", "columns": [column("id", "INTEGER", [inline])], "constraints": [],
                         "options": {"withoutRowid": False}, "ifNotExists": False}},
        {"createTable": {"name": "u", "columns": [column("id", "INTEGER")], "constraints": [separate],
                         "options": {"withoutRowid": False}, "ifNotExists": False}},
    ]


def test_definitions_keep_names_types_and_constraints_as_written(parse_sql: Callable[..., Translation]) -> None:
    """Names keep their case, types keep SQLite's dequoted span, and every constraint maps."""
    sql = ('CREATE TABLE [Big T](a VARCHAR ( 10 ) NOT NULL PRIMARY KEY DESC, "B" "Some" Type UNIQUE, '
           "c DEFAULT -1, d DEFAULT CURRENT_TIMESTAMP, e DEFAULT 'x''y', f, PRIMARY KEY(a), UNIQUE(c, d));"
           "CREATE UNIQUE INDEX i ON `Big T`(a, B); ALTER TABLE t ADD COLUMN z INT DEFAULT y;")
    assert mapped(parse_sql, sql) == [
        {"createTable": {"name": "Big T", "columns": [
            column("a", "VARCHAR ( 10 )", [{"notNull": {"algorithm": None}},
                                           {"primaryKey": {"descending": True, "algorithm": None}}]),
            column("B", "Some", [{"unique": {"algorithm": None}}]),
            column("c", None, [{"default": {"sourceText": "-1", "value": {"negate": {"operand": {"numeric": {"text": "1"}}}}}}]),
            column("d", None, [{"default": {"sourceText": "CURRENT_TIMESTAMP",
                                            "value": {"currentTime": {"keyword": "CURRENT_TIMESTAMP"}}}}]),
            column("e", None, [{"default": {"sourceText": "'x''y'", "value": {"string": {"bytes": list(b"x'y")}}}}]),
            column("f", None)],
            "constraints": [{"primaryKey": {"columns": ["a"], "algorithm": None}},
                            {"unique": {"columns": ["c", "d"], "algorithm": None}}],
            "options": {"withoutRowid": False}, "ifNotExists": False}},
        {"createIndex": {"name": "i", "unique": True, "table": "Big T", "terms": [
            {"expression": {"identifier": {"name": "a", "quote": "none"}}, "descending": False},
            {"expression": {"identifier": {"name": "B", "quote": "none"}}, "descending": False}], "filter": None,
            "ifNotExists": False}},
        {"addColumn": {"table": "t", "column": column("z", "INT", [
            {"default": {"sourceText": "y", "value": {"identifier": {"name": "y", "quote": "none"}}}}])}}]


def test_conditional_creation_records_the_clause(parse_sql: Callable[..., Translation]) -> None:
    """`Frontend/Grammar/Tables.lean` and `Frontend/Grammar/Schema.lean` record IF NOT EXISTS as the flag
    `ifNotExists` of CREATE TABLE and CREATE [UNIQUE] INDEX, and the statement is otherwise as
    without the clause."""
    sql = ("CREATE TABLE IF NOT EXISTS t(a) WITHOUT ROWID; CREATE TABLE t(a) WITHOUT ROWID;"
           "CREATE UNIQUE INDEX IF NOT EXISTS i ON t(a) WHERE a > 0; CREATE UNIQUE INDEX i ON t(a) WHERE a > 0;")
    table, plain_table, index, plain_index = mapped(parse_sql, sql)
    assert table["createTable"]["ifNotExists"] is True and plain_table["createTable"]["ifNotExists"] is False
    assert index["createIndex"]["ifNotExists"] is True and plain_index["createIndex"]["ifNotExists"] is False
    assert {**table["createTable"], "ifNotExists": False} == plain_table["createTable"]
    assert {**index["createIndex"], "ifNotExists": False} == plain_index["createIndex"]


def test_renames_keep_names_and_the_spelling_of_the_column_tokens(parse_sql: Callable[..., Translation]) -> None:
    """RENAME TO and RENAME COLUMN map without a schema name; the old column name stays as written, with its
    quotes, and the new name records whether it was written with a quote."""
    sql = ('ALTER TABLE "T" RENAME TO u; ALTER TABLE t RENAME COLUMN [Old] TO "New"; ALTER TABLE t RENAME a TO b;')
    assert mapped(parse_sql, sql) == [
        {"renameTable": {"table": "T", "newName": "u"}},
        {"renameColumn": {"table": "t", "column": "Old", "newName": "New", "columnToken": "[Old]", "quoted": True}},
        {"renameColumn": {"table": "t", "column": "a", "newName": "b", "columnToken": "a", "quoted": False}}]


def test_drop_column_keeps_the_column_as_written(parse_sql: Callable[..., Translation]) -> None:
    """DROP COLUMN maps with and without the word COLUMN; the name is unquoted and the token stays as
    written, because SQLite prints the token in its error for a missing column."""
    sql = 'ALTER TABLE "T" DROP COLUMN [Old]; ALTER TABLE t DROP a;'
    assert mapped(parse_sql, sql) == [
        {"dropColumn": {"table": "T", "column": "Old", "columnToken": "[Old]"}},
        {"dropColumn": {"table": "t", "column": "a", "columnToken": "a"}}]


def test_collations_keep_their_names_as_written(parse_sql: Callable[..., Translation]) -> None:
    """`COLLATE` maps on a column, quoted or not, and as an expression, also in `ORDER BY` and
    an index term, with the name as written; resolution decides what the name means
    (ADR 0014, slice 3)."""
    sql = ("CREATE TABLE t(a TEXT COLLATE NoCase, b COLLATE 'rtrim');"
           "SELECT a COLLATE binary = b FROM t ORDER BY b COLLATE nocase DESC;"
           "CREATE INDEX i ON t(a COLLATE rtrim);")
    a, b = {"identifier": {"name": "a", "quote": "none"}}, {"identifier": {"name": "b", "quote": "none"}}
    table, query, index = mapped(parse_sql, sql)
    assert table["createTable"]["columns"] == [column("a", "TEXT", [{"collate": {"name": "NoCase"}}]),
                                               column("b", None, [{"collate": {"name": "rtrim"}}])]
    assert query["select"]["columns"][0]["expression"]["value"] == {
        "compare": {"operator": "eq", "left": {"collate": {"operand": a, "name": "binary"}}, "right": b}}
    assert query["select"]["orderBy"] == [{"expression": {"collate": {"operand": b, "name": "nocase"}},
                                           "descending": True}]
    assert index["createIndex"]["terms"] == [{"expression": {"collate": {"operand": a, "name": "rtrim"}},
                                              "descending": False}]


@pytest.mark.parametrize("mode", ["", " DEFERRED", " IMMEDIATE", " EXCLUSIVE"])
@pytest.mark.parametrize("transaction", ["", " TRANSACTION"])
def test_begin_preserves_the_access_mode(
        parse_sql: Callable[..., Translation], mode: str, transaction: str) -> None:
    """Plain BEGIN retains its original encoding. Explicit modes survive translation."""
    begin = f"BEGIN{mode}{transaction};"
    expected = {"begin": {"mode": mode.strip().lower()}} if mode else "begin"
    assert mapped(parse_sql, f"{begin} COMMIT; {begin} ROLLBACK;") == [expected, "commit", expected, "rollback"]


def test_writes_keep_rows_assignments_and_numeric_text(parse_sql: Callable[..., Translation]) -> None:
    """INSERT keeps its optional columns and rows, with no ON CONFLICT clauses; UPDATE keeps
    assignments and its filter."""
    sql = ("BEGIN DEFERRED TRANSACTION; INSERT INTO t VALUES (0x1F, \"q\"), (NULL, X'00ff'); "
           "INSERT INTO t(a) VALUES (+1_000); UPDATE t SET a = -2.5, b = 'é' WHERE id == 3; "
           "UPDATE t SET a = 1; END; ROLLBACK TRANSACTION;")
    assert mapped(parse_sql, sql) == [
        {"begin": {"mode": "deferred"}},
        {"insert": {"table": "t", "columns": None, "rows": [
            [{"numeric": {"text": "0x1F"}}, {"identifier": {"name": "q", "quote": "double"}}],
            ["null", {"blob": {"bytes": [0, 255]}}]], "conflicts": [], "algorithm": None, "returning": []}},
        {"insert": {"table": "t", "columns": ["a"], "rows": [
            [{"positive": {"operand": {"numeric": {"text": "1_000"}}}}]], "conflicts": [], "algorithm": None,
            "returning": []}},
        {"update": {"table": "t", "assignments": [
            ["a", {"negate": {"operand": {"numeric": {"text": "2.5"}}}}],
            ["b", {"string": {"bytes": list("é".encode())}}]],
            "filter": {"compare": {"operator": "eq", "left": {"identifier": {"name": "id", "quote": "none"}},
                                  "right": {"numeric": {"text": "3"}}}}, "returning": []}},
        {"update": {"table": "t", "assignments": [["a", {"numeric": {"text": "1"}}]], "filter": None, "returning": []}},
        "commit", "rollback"]


@pytest.mark.parametrize(("sql", "refused"), [
    ("CREATE TEMP TABLE t(a);", "TEMP"), ("CREATE TEMP TABLE IF NOT EXISTS t(a);", "TEMP"),
    ("CREATE TABLE IF NOT EXISTS main.t(a);", ".t"), ("CREATE TABLE IF NOT EXISTS t AS SELECT 1;", "AS SELECT 1"),
    ("CREATE TABLE IF NOT EXISTS t(a DEFAULT (1+2));", "DEFAULT (1+2)"),
    ("CREATE INDEX IF NOT EXISTS main.i ON t(a);", ".i"),
    ("CREATE TABLE main.t(a);", ".t"), ("CREATE TABLE t(a) STRICTER;", "STRICTER"),
    ("CREATE TABLE t AS SELECT 1;", "AS SELECT 1"),
    ("CREATE TABLE t(a, UNIQUE(a COLLATE NOCASE));", "a COLLATE NOCASE"),
    ("CREATE TABLE t(a, FOREIGN KEY (a DESC) REFERENCES p);", "DESC"), ("CREATE TABLE t(a, PRIMARY KEY(a DESC));", "DESC"),
    ("CREATE TABLE t(a DEFAULT (datetime('now','localtime')));", "DEFAULT (datetime('now','localtime'))"),
    ("CREATE TABLE t(a DEFAULT (random()));", "DEFAULT (random())"),
    ('CREATE TABLE t(a DEFAULT (NOT "true"));', 'DEFAULT (NOT "true")'),
    ("CREATE TABLE t(a DEFAULT (foo));", "DEFAULT (foo)"),
    ("ALTER TABLE main.t DROP COLUMN a;", "main.t"),
    ("ALTER TABLE main.t RENAME TO u;", "main.t"), ("BEGIN IMMEDIATE TRANSACTION named;", "TRANSACTION named"),
    ("UPDATE OR REPLACE t SET a = 1;", "OR REPLACE"), ("CREATE TRIGGER r AFTER INSERT ON t BEGIN INSERT INTO t SELECT 1; END;", "SELECT 1"),
    ("INSERT INTO t VALUES (a & 1);", "a & 1"), ("UPDATE t SET a = 1 WHERE a IN u;", "a IN u"),
    ("UPDATE t SET (a, b) = (1, 2);", "(a, b) = (1, 2)"), ("EXPLAIN SELECT 1;", "EXPLAIN SELECT 1;"),
])
def test_syntax_without_a_constructor_is_unsupported_at_its_range(
        parse_sql: Callable[..., Translation], sql: str, refused: str) -> None:
    """Each refusal is UNSUPPORTED and its byte range is the refused syntax."""
    with pytest.raises(SqlError) as raised:
        parse_sql(sql).statements()
    assert raised.value.status == "UNSUPPORTED"
    assert sql.encode()[raised.value.start:raised.value.end].decode() == refused


@pytest.mark.parametrize(("sql", "advice"), [
    ("UPDATE t SET (a, b) = (1, 2);", "rewrite it with the modeled forms: CREATE TABLE"),
    ("CREATE TRIGGER r AFTER INSERT ON t BEGIN INSERT INTO t SELECT 1; END;", "write INSERT ... VALUES (...)"),
    ("CREATE TABLE t(a DEFAULT (1+2));", "use NOT NULL, PRIMARY KEY, UNIQUE, COLLATE, CHECK, REFERENCES or DEFAULT with a literal"),
    ("VACUUM;", "the model runs CREATE TABLE"),
])
def test_refusals_say_which_form_to_use(parse_sql: Callable[..., Translation], sql: str, advice: str) -> None:
    """Refusals from `require`, `leftList`, `valueRows` and the dispatch (`Shapes.lean`, `Writes.lean`,
    `Statements.lean`) name the modeled forms."""
    with pytest.raises(SqlError) as raised:
        parse_sql(sql).statements()
    assert advice in str(raised.value)


@pytest.mark.parametrize("literal", ["X'00ff'", "x'00FF'", "- 7", "-7", "(DateTime( 'NOW' ))", "(datetime('now'))",
                                     "(datetime('now') -- note\n)", "(1)", "( /*a*/ 1 /*b*/ )", "(TrUe)",
                                     "('hello')", "(- 7)", "(+42)", '"true"', "[true]", "`true`", "'a''b'", "null"])
def test_default_source_spelling(parse_sql: Callable[..., Translation], literal: str) -> None:
    """SQLite catalog text omits the DEFAULT parentheses and preserves literal spelling."""
    statement = mapped(parse_sql, f"CREATE TABLE t(v BLOB DEFAULT {literal});")[0]
    constraint = statement["createTable"]["columns"][0]["constraints"][0]
    assert constraint["default"]["sourceText"] == literal.removeprefix("(").removesuffix(")").strip()
