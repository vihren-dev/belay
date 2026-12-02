"""Authored coverage cases of the queries whose result is one permitted result (ADR 0035, slice 2).

A query of one block that is not compound, has no subquery and no derived source gives one
permitted result where its result depends on a choice of SQLite: `DISTINCT` over rows that are
equal and differ, also under `RTRIM`, with two columns, with `ORDER BY`, with `LIMIT` and over
the integer 1 and the real 1.0; `GROUP BY` under `NOCASE` with the grouping column in the
result, alone and next to `min` or `max` over rows that tie; `group_concat`, `string_agg` and
`json_group_array` without `ORDER BY`; `min` and `max` over ties; a `HAVING` that reads such an
aggregate; and `LIMIT 0`, literal and bound, over such an aggregate. The control cases put the same
`DISTINCT` where the model keeps its refusal at this slice: in `INSERT ... SELECT`, a derived
source, a common table, a view, a compound term, a trigger step and next to a subquery; and a
result column outside `GROUP BY` next to an aggregate, which the model does not model. The
data has real ties, so that a wrong choice changes the rows. Native SQLite is the only source of
outcomes. The cases use `conformance.authored_queries.QueryCase`, and the bound cases
`conformance.authored_parameters.ParameterCase`.
"""

from conformance.authored_parameters import ParameterCase, integer, records as parameter_records
from conformance.authored_queries import QueryCase, records as query_records
from conformance.case_format import Json

TIES = ("CREATE TABLE t(id INTEGER PRIMARY KEY, c TEXT COLLATE NOCASE, r TEXT COLLATE RTRIM, n, g INTEGER); "
        "INSERT INTO t VALUES (1, 'acme', 'x', 1, 1), (2, 'ACME', 'x ', 1.0, 1), (3, 'beta', 'y', 2, 2), "
        "(4, 'Beta', 'y  ', 2.0, 2), (5, 'a', 'z', 3, 3), (6, 'A', 'z', 3, 3);")
"""Three groups `g` of two rows each, whose `c` values are equal under `NOCASE`, whose `r` values
are equal under `RTRIM`, and whose `n` values are an integer and an equal real (the last group
has two integers)."""
TRIGGER = TIES + (" CREATE TABLE w(k); CREATE TABLE log(c TEXT); "
                  "CREATE TRIGGER w_log AFTER INSERT ON w BEGIN INSERT INTO log SELECT DISTINCT c FROM t; END;")
"""The ties, with a trigger whose step inserts a `DISTINCT` of `c`."""

DISTINCT = "R-14442-41305"
"""SQLite: SELECT DISTINCT removes duplicate rows from the result rows."""
DISTINCT_COLLATION = "R-47709-27231"
"""SQLite: the usual rules select the collation that compares text values for DISTINCT."""
NUMERIC_EQUAL = "R-51848-06142"
"""SQLite: INTEGER and REAL values that are numerically equal are equal when they are grouped."""
ORDER_COLLATION = "R-27301-09658"
"""SQLite: an ORDER BY column sorts with the column's collation."""
LIMIT = "R-37911-51642"
"""SQLite: LIMIT places an upper bound on the number of rows returned."""
GROUP_COLLATION = "R-10470-30318"
"""SQLite: GROUP BY values compare under the collation of the expression."""
GROUP_ROW = "R-62913-19830"
"""SQLite: a non-aggregate expression of a group is evaluated against one arbitrary row of the group."""
DATASET_ROW = "R-26684-40576"
"""SQLite: without GROUP BY, a non-aggregate expression is evaluated for one arbitrary row."""
GROUP_CONCAT = "R-56088-25150"
"""SQLite: group_concat() returns the concatenation of all non-NULL values of X."""
STRING_AGG = "R-07264-38747"
"""SQLite: string_agg(X,Y) is an alias for group_concat(X,Y)."""
MIN = "R-16028-39081"
"""SQLite: the min() aggregate returns the minimum non-NULL value of the group."""
MAX = "R-52585-35928"
"""SQLite: the max() aggregate returns the maximum value of the group."""
HAVING = "R-04132-09474"
"""SQLite: an aggregate HAVING clause is evaluated across all rows of the group."""
RESULTS = "R-08669-22397"
"""SQLite: a simple SELECT returns one column for each result expression; the JSON functions have
no requirement marks of their own."""


def definitions() -> list[QueryCase]:
    """The cases of the newly permitted shapes, then the control cases."""
    def case(name: str, sql: str, requirements: tuple[str, ...], *features: str, setup: str = TIES) -> QueryCase:
        """Give a case its name prefix and the setup with ties."""
        return QueryCase("permitted-" + name, setup, sql, requirements, features)

    return [
        case("distinct-nocase", "SELECT DISTINCT c FROM t;", (DISTINCT, DISTINCT_COLLATION), "distinct", "nocase"),
        case("distinct-rtrim", "SELECT DISTINCT r FROM t;", (DISTINCT, DISTINCT_COLLATION), "distinct", "rtrim"),
        case("distinct-two-columns", "SELECT DISTINCT c, r FROM t;", (DISTINCT, DISTINCT_COLLATION), "distinct",
             "two-columns"),
        case("distinct-order-by", "SELECT DISTINCT c FROM t ORDER BY c; SELECT DISTINCT c FROM t ORDER BY 1 DESC;",
             (DISTINCT, ORDER_COLLATION), "distinct", "order-by"),
        case("distinct-limit", "SELECT DISTINCT c FROM t LIMIT 2; "
             "SELECT DISTINCT c FROM t ORDER BY c LIMIT 1 OFFSET 1;", (DISTINCT, LIMIT), "distinct", "limit"),
        case("distinct-integer-real", "SELECT DISTINCT n FROM t;", (DISTINCT, NUMERIC_EQUAL), "distinct",
             "storage-class"),
        case("group-grouping-column", "SELECT c, count(*) FROM t GROUP BY c;", (GROUP_COLLATION, GROUP_ROW),
             "group-by", "nocase"),
        case("group-concat-table", "SELECT group_concat(c) FROM t; SELECT string_agg(c, ';') FROM t;",
             (GROUP_CONCAT, STRING_AGG), "group_concat", "string_agg"),
        case("group-concat-groups", "SELECT g, group_concat(c) FROM t GROUP BY g;", (GROUP_CONCAT,), "group_concat",
             "group-by"),
        case("min-max-ties", "SELECT min(c), max(c) FROM t; SELECT g, min(c), max(c) FROM t GROUP BY g;",
             (MIN, MAX), "min", "max", "nocase"),
        case("group-row-min-max", "SELECT c, max(n) FROM t GROUP BY c; SELECT c, min(n) FROM t GROUP BY c;",
             (MIN, MAX, GROUP_ROW), "min", "max", "group-by", "group-row"),
        case("json-group-array", "SELECT json_group_array(c) FROM t; SELECT g, json_group_array(c) FROM t GROUP BY g;",
             (RESULTS,), "json_group_array"),
        case("having-reads-choice", "SELECT g FROM t GROUP BY g HAVING group_concat(c) = 'acme,ACME'; "
             "SELECT g FROM t GROUP BY g HAVING max(c) = 'A';", (HAVING, GROUP_CONCAT, MAX), "having"),
        case("limit-zero-aggregate", "SELECT group_concat(c) FROM t LIMIT 0; "
             "SELECT g, max(c) FROM t GROUP BY g LIMIT 0;", (LIMIT, GROUP_CONCAT, MAX), "limit-zero"),
        *control_cases(),
    ]


def control_cases() -> list[QueryCase]:
    """The control cases, where the model keeps its refusal at this slice: a `DISTINCT` over ties
    in a statement or a source that slice 2 does not cover, and a result column outside `GROUP BY`
    next to an aggregate, which the model does not model."""
    def case(name: str, sql: str, requirements: tuple[str, ...], *features: str, setup: str = TIES) -> QueryCase:
        """Give a control case its name prefix and the control feature."""
        return QueryCase("permitted-control-" + name, setup, sql, requirements, ("control", *features))

    distinct = (DISTINCT, DISTINCT_COLLATION)
    return [
        case("insert-select", "INSERT INTO u SELECT DISTINCT c FROM t; SELECT c FROM u;", distinct, "insert-select",
             setup=TIES + " CREATE TABLE u(c TEXT);"),
        case("derived-source", "SELECT c FROM (SELECT DISTINCT c FROM t);", distinct, "derived-source"),
        case("common-table", "WITH d AS (SELECT DISTINCT c FROM t) SELECT c FROM d;", distinct, "common-table"),
        case("view", "SELECT c FROM v;", distinct, "view", setup=TIES + " CREATE VIEW v AS SELECT DISTINCT c FROM t;"),
        case("compound-term", "SELECT DISTINCT c FROM t UNION ALL SELECT 'z';", distinct, "compound"),
        case("trigger-step", "INSERT INTO w VALUES (1); SELECT c FROM log;", distinct, "trigger", setup=TRIGGER),
        case("subquery", "SELECT DISTINCT c, (SELECT 1) FROM t;", distinct, "subquery"),
        case("bare-column-group", "SELECT r, count(*) FROM t GROUP BY c;", (GROUP_COLLATION, GROUP_ROW),
             "bare-column", "group-by"),
        case("bare-column-max", "SELECT id, max(c) FROM t;", (MAX, DATASET_ROW), "bare-column", "max"),
        case("bare-column-max-group", "SELECT g, id, max(c) FROM t GROUP BY g;", (MAX, GROUP_ROW), "bare-column",
             "max", "group-by"),
    ]


def bound_cases() -> list[ParameterCase]:
    """The cases whose `LIMIT` is a bound parameter with the value 0."""
    return [ParameterCase("permitted-limit-zero-bound", TIES,
                          "SELECT group_concat(c) FROM t LIMIT ?; SELECT DISTINCT c FROM t LIMIT ?;",
                          (LIMIT, GROUP_CONCAT, DISTINCT), ("limit-zero", "parameter"),
                          ((integer(0),), (integer(0),)))]


def records(cases: list[QueryCase] | None = None) -> list[dict[str, Json]]:
    """Record each case natively as a version 5 record with outputs, in the part
    `permitted-results`: the cases of {definitions}, then the bound cases of {bound_cases}."""
    selected = definitions() if cases is None else cases
    bound = [{**record, "part": "permitted-results"} for record in parameter_records(bound_cases())]
    return query_records(selected, part="permitted-results") + (bound if cases is None else [])
