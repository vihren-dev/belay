"""Check that Frontend.Grammar.Tables keeps the target independent of its query."""

from collections.abc import Callable

import pytest

from belay.sqlite.errors import SqlError
from conformance.sql_text import Translation

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_native, pytest.mark.timeout(30)]


def test_create_table_as_query(parse_sql: Callable[..., Translation]) -> None:
    """Preserve qualification, UTF-8 ranges, parameter numbers and comment-bearing column names."""
    sql = "  CREATE TEMP TABLE IF NOT EXISTS temp.α AS SELECT ?4 /* tag */, (SELECT ?);"
    [statement] = parse_sql(sql).statements()
    table = statement.value["createTableAs"]
    assert sql.encode()[statement.start:statement.end].decode() == sql.strip().removesuffix(";")
    assert (table["name"], table["schema"], table["temporary"], table["ifNotExists"]) == ("α", "temp", "TEMP", True)
    assert table["query"]["columns"][0]["expression"]["text"] == "?4 /* tag */"
    assert table["subqueries"][0]["columns"][0]["expression"]["value"] == {"parameter": {"number": 5}}


def test_single_values_row(parse_sql: Callable[..., Translation]) -> None:
    """VALUES names columns by position even when the expressions have their own names."""
    [statement] = parse_sql("CREATE TABLE t AS VALUES(1,2);").statements()
    table = statement.value["createTableAs"]
    assert [col["expression"]["alias"] for col in table["query"]["columns"]] == ["column1", "column2"]


def test_values_row_scopes(parse_sql: Callable[..., Translation]) -> None:
    """Each VALUES row owns its nested queries and shares the statement's parameter numbering."""
    [statement] = parse_sql("CREATE TABLE t AS VALUES(?, (SELECT ?3)), (?, ?);").statements()
    table = statement.value["createTableAs"]
    assert table["query"]["compound"] == {"first": 0, "rest": [["unionAll", 2]]}
    first, nested, second = table["subqueries"]
    assert [first["parent"], nested["parent"], second["parent"]] == [None, 0, None]
    assert [col["expression"]["value"] for col in second["columns"]] == [
        {"parameter": {"number": 4}}, {"parameter": {"number": 5}}]


def test_defer_unsupported_source(parse_sql: Callable[..., Translation]) -> None:
    """A no-op can skip a grammatically valid but unmodeled source, including its partial work."""
    first, second = parse_sql("CREATE TABLE IF NOT EXISTS t AS SELECT (SELECT 1), 1 & ?3; SELECT ?;").statements()
    table = first.value["createTableAs"]
    assert table["ifNotExists"] is True and table["query"] is None
    assert not table.get("subqueries")
    assert second.value["select"]["columns"][0]["expression"]["value"] == {"parameter": {"number": 1}}


@pytest.mark.parametrize("body", ["SELECT FROM", "VALUES(1),(1,2)", "SELECT ?0"])
def test_invalid_source(parse_sql: Callable[..., Translation], body: str) -> None:
    """SQLite's parse-time errors still apply even when the target already exists."""
    with pytest.raises(SqlError) as raised:
        parse_sql(f"CREATE TABLE IF NOT EXISTS t AS {body};").statements()
    assert raised.value.status == "INPUT_ERROR"
