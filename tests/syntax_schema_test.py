"""Check schema names in FROM sources and column references, including the initial schema of ADR 0017."""

from collections.abc import Callable

import pytest

from conformance.sql_text import Translation

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_native]


def test_the_initial_schema_before_maps_to_a_schema_field(parse_sql: Callable[..., Translation]) -> None:
    """`tableReference` and `queryExpressionWith`: the schema name
    `before`, written in any letter case, is the `schema` of a table source and of a qualified column
    (ADR 0017, S6); an alias and a quoted name containing a dot keep their ordinary two-part forms."""
    [query] = [item.value for item in parse_sql(
        'SELECT before.t.a, BEFORE.x.b, before.a, "before.t".a FROM before.t, Before.u AS x, t AS before;').statements()]
    select = query["select"]
    assert [item["expression"]["value"] for item in select["columns"]] == [
        {"qualified": {"source": "t", "column": "a", "schema": "before"}},
        {"qualified": {"source": "x", "column": "b", "schema": "BEFORE"}},
        {"qualified": {"source": "before", "column": "a", "schema": None}},
        {"qualified": {"source": "before.t", "column": "a", "schema": None}}]
    assert select["source"] == {"table": "t", "alias": None, "arguments": None, "query": None, "schema": "before"}
    assert [join["source"] for join in select["joins"]] == [
        {"table": "u", "alias": "x", "arguments": None, "query": None, "schema": "Before"},
        {"table": "t", "alias": "before", "arguments": None, "query": None, "schema": None}]


def test_current_schema_sources_keep_their_spelling_and_aliases(parse_sql: Callable[..., Translation]) -> None:
    """Check that tableReference preserves the two distinct owners of same-named tables in one query."""
    [query] = [item.value for item in parse_sql("SELECT m.a, s.a FROM MaIn.t AS m, TeMp.t AS s;").statements()]
    select = query["select"]
    assert select["source"] == {"table": "t", "alias": "m", "arguments": None, "query": None, "schema": "MaIn"}
    assert [join["source"] for join in select["joins"]] == [
        {"table": "t", "alias": "s", "arguments": None, "query": None, "schema": "TeMp"}]


@pytest.mark.parametrize("schema", ["main", "temp", "temporary", "aux"])
def test_schema_lookup_is_deferred_to_resolution(parse_sql: Callable[..., Translation], schema: str) -> None:
    """The translator keeps even unknown schemas and distinguishes a quoted dot from a separator."""
    [item] = parse_sql(f'SELECT {schema}.z.a FROM {schema}."t.x" AS z;').statements()
    select = item.value["select"]
    assert select["columns"][0]["expression"]["value"] == {
        "qualified": {"source": "z", "column": "a", "schema": schema}}
    assert select["source"] == {"table": "t.x", "alias": "z", "arguments": None, "query": None, "schema": schema}


@pytest.mark.parametrize("schema", ["main", "temp"])
def test_qualified_functions_keep_their_arguments(parse_sql: Callable[..., Translation], schema: str) -> None:
    """The qualifier belongs to the source even when the source has arguments."""
    [item] = parse_sql(f"SELECT a FROM {schema}.json_each('[1]');").statements()
    assert item.value["select"]["source"] == {
        "schema": schema, "table": "json_each", "alias": None, "query": None,
        "arguments": [{"string": {"bytes": list(b"[1]")}}]}


@pytest.mark.parametrize(("sql", "kind"), [
    ("CREATE TABLE main.t(a)", "createTable"),
    ("CREATE TABLE IF NOT EXISTS main.t(a)", "createTable"),
    ("CREATE INDEX IF NOT EXISTS main.i ON t(a)", "createIndex"),
    ("ALTER TABLE main.t ADD COLUMN c", "addColumn"),
    ("ALTER TABLE main.t DROP COLUMN [a]", "dropColumn"),
    ("ALTER TABLE main.t RENAME COLUMN [a] TO [b]", "renameColumn"),
    ("ALTER TABLE main.t RENAME TO u", "renameTable"),
    ("INSERT INTO main.t VALUES (1)", "insert"),
    ("INSERT INTO main.t DEFAULT VALUES", "insert"),
    ("INSERT INTO main.t SELECT a FROM t", "insertSelect"),
    ("UPDATE main.t AS z SET a = z.a", "update"),
    ("DELETE FROM main.t", "delete"),
    ("DELETE FROM main.t AS z WHERE z.a = 1", "delete"),
])
def test_qualified_targets_keep_all_other_fields(
        parse_sql: Callable[..., Translation], sql: str, kind: str) -> None:
    """Only the target's schema changes. The range covers the complete statement in UTF-8 bytes."""
    text = f"/* α */ {sql}; {sql.replace('main.', '')};"
    qualified, plain = parse_sql(text).statements()
    assert qualified.value == {kind: {**plain.value[kind], "schema": "main"}}
    assert text.encode()[qualified.start:qualified.end].decode() == sql


@pytest.mark.parametrize("keyword", ["TEMP", "TeMpOrArY"])
@pytest.mark.parametrize("clause", ["", "IF NOT EXISTS "])
def test_temporary_table_keeps_keyword_and_schema_separate(
        parse_sql: Callable[..., Translation], keyword: str, clause: str) -> None:
    """The keyword has its own spelling, independent of an explicit schema and existence check."""
    [item] = parse_sql(f"CREATE {keyword} TABLE {clause}TeMp.t(a);").statements()
    table = item.value["createTable"]
    assert (table["temporary"], table["schema"], table["name"], table["ifNotExists"]) == (
        keyword, "TeMp", "t", bool(clause))
