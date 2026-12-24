"""Check schema names in FROM sources and column references, including the initial schema of ADR 0017."""

from collections.abc import Callable

import pytest

from belay.sqlite.errors import SqlError
from conformance.sql_text import Translation

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_native]


def test_the_initial_schema_before_maps_to_a_schema_field(parse_sql: Callable[..., Translation]) -> None:
    """`sourceSchema` and `queryExpressionWith`: the schema name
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
    """Check that sourceSchema preserves the two distinct owners of same-named tables in one query."""
    [query] = [item.value for item in parse_sql("SELECT m.a, s.a FROM MaIn.t AS m, TeMp.t AS s;").statements()]
    select = query["select"]
    assert select["source"] == {"table": "t", "alias": "m", "arguments": None, "query": None, "schema": "MaIn"}
    assert [join["source"] for join in select["joins"]] == [
        {"table": "t", "alias": "s", "arguments": None, "query": None, "schema": "TeMp"}]


@pytest.mark.parametrize(("sql", "refused"), [
    ("SELECT temp.t.a FROM t;", "temp.t.a"), ("SELECT a FROM temporary.t;", ".t"),
    ("SELECT a FROM main.json_each('[1]');", ".json_each"),
    ("SELECT a FROM temp.json_each('[1]');", ".json_each"),
])
def test_unsupported_schema_references_report_their_range(
        parse_sql: Callable[..., Translation], sql: str, refused: str) -> None:
    """Check refusals of unknown schema names, qualified functions and three-part TEMP columns."""
    with pytest.raises(SqlError) as raised:
        parse_sql(sql).statements()
    assert raised.value.status == "UNSUPPORTED"
    assert sql.encode()[raised.value.start:raised.value.end].decode() == refused
