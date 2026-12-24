"""The mapping of DROP TABLE, DROP VIEW, DROP TRIGGER and DROP INDEX to Syntax JSON (`drop` in `packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/Schema.lean`,
through the text package's program).

ADR 0014, slice 7: the translation keeps the schema and local name separate and `IF EXISTS` as a flag.
"""

from collections.abc import Callable

import pytest

from conformance.sql_text import Translation

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_native]


def mapped(parse_sql: Callable[..., Translation], sql: str) -> list[object]:
    """Return the syntax JSON of every statement of the SQL."""
    return [item.value for item in parse_sql(sql).statements()]


def test_drops_keep_the_name_and_if_exists(parse_sql: Callable[..., Translation]) -> None:
    """`drop` maps each form to its constructor, with the dequoted name and `ifExists`."""
    sql = ('DROP TABLE [Big T]; DROP TABLE IF EXISTS t; DROP INDEX "I"; drop index if exists i;'
           'DROP VIEW [Mixed V]; drop view if exists v;')
    assert mapped(parse_sql, sql) == [
        {"dropTable": {"name": "Big T", "ifExists": False}}, {"dropTable": {"name": "t", "ifExists": True}},
        {"dropIndex": {"name": "I", "ifExists": False}}, {"dropIndex": {"name": "i", "ifExists": True}},
        {"dropView": {"name": "Mixed V", "ifExists": False}}, {"dropView": {"name": "v", "ifExists": True}}]


@pytest.mark.parametrize(("kind", "schema", "name", "exists"), [
    ("Table", "main", "t", False), ("Index", "temp", "i", True),
    ("View", "main", "v", False), ("Trigger", "TeMp", "r.x", True),
])
def test_drop_keeps_the_schema_and_local_name(
        parse_sql: Callable[..., Translation], kind: str, schema: str, name: str, exists: bool) -> None:
    """The schema is independent of the object type and IF EXISTS flag."""
    clause = "IF EXISTS " if exists else ""
    sql = f"DROP {kind} {clause}{schema}.[{name}];"
    assert mapped(parse_sql, sql) == [{"drop" + kind: {"name": name, "schema": schema, "ifExists": exists}}]
