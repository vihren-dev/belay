"""Authored coverage cases of the queries whose result is one permitted result (ADR 0035, slice 2).

Native SQLite supplies the outcomes. The cases cover `DISTINCT` under `NOCASE`, `RTRIM`
and numeric equality. They include multi-column results, `ORDER BY`, `LIMIT` and `OFFSET`.
Grouped queries project grouping columns and read ties through `min`, `max` and `HAVING`.
The order-sensitive aggregates include `group_concat`, `string_agg`, `json_group_array`,
`json_group_object`, `jsonb_group_array` and `jsonb_group_object`. A literal or bound
`LIMIT 0` gives no rows. The `sum` of two positive integers overflows in every order.
A third, negative integer makes the overflow depend on the order.

The controls cover order-dependent overflow, bare columns and `DISTINCT` in writes, sources,
compound terms, trigger steps and subqueries. An index changes which sort key SQLite keeps
for duplicate outputs. A grouped query gives equal outputs with different sort keys. Its
outer `EXISTS` reads whether a row exists. The cases use `QueryCase` and `ParameterCase`.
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
ORDERED = ("CREATE TABLE s(id INTEGER PRIMARY KEY, c INTEGER, g INTEGER); "
           "INSERT INTO s VALUES (1, 1, 3), (2, 2, 2), (3, 1, 1); CREATE INDEX s_g ON s(g);")
"""Two rows with the same `c` and different `g`, and an index on `g`. SQLite reads the rows of
`SELECT DISTINCT c FROM s ORDER BY g` through the index and keeps the row `(1, 1)` of the class
`c = 1`, not the first row `(1, 3)` in the order of the table. So the order of the kept rows is
`1, 2`, and in the order of the table it is `2, 1`."""
GROUP_SORT = ("CREATE TABLE s(c TEXT COLLATE NOCASE, g, n); "
              "INSERT INTO s VALUES ('A',2,2), ('A',1,0), ('a',1,2), ('B',3,2);")
"""Two groups project A. The maximum in group 1 has the binary sort key a."""
GROUP_DISTINCT = "SELECT DISTINCT +c AS k, max(n) FROM s GROUP BY 1,g ORDER BY +c COLLATE BINARY"
"""The model projects the first row of each group and sorts by its maximum row."""
ORDER_TRIGGER = ORDERED + (" CREATE TABLE w(k); "
                           "CREATE TRIGGER w_read AFTER INSERT ON w BEGIN SELECT DISTINCT c FROM s ORDER BY g; END;")
"""The rows of `ORDERED`, with a trigger whose step reads the `DISTINCT` of `c` in the order of `g`."""
TRIGGER = TIES + (" CREATE TABLE w(k); CREATE TABLE log(c TEXT); "
                  "CREATE TRIGGER w_log AFTER INSERT ON w BEGIN INSERT INTO log SELECT DISTINCT c FROM t; END;")
"""The ties, with a trigger whose step inserts a `DISTINCT` of `c`."""

DISTINCT = "R-14442-41305"
"""SQLite: SELECT DISTINCT removes duplicate rows from the result rows."""
DISTINCT_COLLATION = "R-47709-27231"
"""SQLite: the usual rules select the collation that compares text values for DISTINCT."""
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
SUM_OVERFLOW = "R-08904-24719"
"""SQLite reports an integer overflow if an intermediate integer sum overflows."""
SUM_PAIR = "CREATE TABLE s(x); INSERT INTO s VALUES (9223372036854775807), (1);"
"""Two integers whose sum overflows in either order."""
IN_SUBQUERY = "R-15810-56691"
"""SQLite: the IN and NOT IN operators take a list of values or a subquery on the right."""
EXISTS = "R-58553-63740"
"""SQLite: EXISTS is 1 if the SELECT would return one or more rows."""
FIRST_ROW = "R-18318-14995"
"""SQLite: the value of a subquery expression is the first row of the result."""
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
        case("distinct-integer-real", "SELECT DISTINCT n FROM t;", (DISTINCT,), "distinct",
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
        case("json-group-object", "SELECT json_group_object(c, g) FROM t;",
             (RESULTS,), "json_group_object"),
        case("jsonb-group-array", "SELECT jsonb_group_array(c) FROM t;",
             (RESULTS,), "jsonb_group_array"),
        case("jsonb-group-object", "SELECT jsonb_group_object(c, g) FROM t;",
             (RESULTS,), "jsonb_group_object"),
        case("sum-always-overflows", "SELECT sum(x) FROM s;", (SUM_OVERFLOW,), "sum",
             setup=SUM_PAIR),
        case("exists-group-sort", f"SELECT EXISTS ({GROUP_DISTINCT});", (DISTINCT, MAX, EXISTS),
             "order-unread", setup=GROUP_SORT),
        case("having-reads-choice", "SELECT g FROM t GROUP BY g HAVING group_concat(c) = 'acme,ACME'; "
             "SELECT g FROM t GROUP BY g HAVING max(c) = 'A';", (HAVING, GROUP_CONCAT, MAX), "having"),
        case("limit-zero-aggregate", "SELECT group_concat(c) FROM t LIMIT 0; "
             "SELECT g, max(c) FROM t GROUP BY g LIMIT 0;", (LIMIT, GROUP_CONCAT, MAX), "limit-zero"),
        *control_cases(),
    ]


def control_cases() -> list[QueryCase]:
    """The control cases, where the model keeps its refusal at this slice: a `DISTINCT` over ties
    in a statement or a source that slice 2 does not cover; a `DISTINCT` whose `ORDER BY` key is
    not a result column, which the model does not resolve, in a reader that sees the order of the
    kept rows (a scalar subquery, `IN` with `LIMIT`, a derived source read by an outer `LIMIT`
    or `group_concat`, and
    `INSERT ... SELECT`, where SQLite's result differs from the first row of each class) and in a
    reader that does not (`IN` without `LIMIT`, `EXISTS` and a trigger step); and a result column
    outside `GROUP BY` next to an aggregate. A grouped `DISTINCT` can keep
    different sort keys for equal outputs. The `sum` control overflows in only some orders."""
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
        case("order-unread-subquery", "SELECT 1 IN (SELECT DISTINCT c FROM s ORDER BY g); "
             "SELECT EXISTS (SELECT DISTINCT c FROM s ORDER BY g LIMIT 1 OFFSET 1);",
             (DISTINCT, IN_SUBQUERY, EXISTS), "subquery", "order-unread", setup=ORDERED),
        case("order-unread-trigger", "INSERT INTO w VALUES (1); SELECT k FROM w;", (DISTINCT,), "trigger",
             "order-unread", setup=ORDER_TRIGGER),
        case("sum-order-overflow", "SELECT sum(x) FROM s;", (SUM_OVERFLOW,), "sum",
             setup=SUM_PAIR + " INSERT INTO s VALUES (-1);"),
        case("distinct-group-sort", f"SELECT group_concat(k) FROM ({GROUP_DISTINCT});",
             (DISTINCT, MAX, GROUP_CONCAT), "order-read", setup=GROUP_SORT),
        case("distinct-hidden-sort", "SELECT group_concat(c) FROM "
             "(SELECT DISTINCT c FROM s ORDER BY g);", (DISTINCT, GROUP_CONCAT),
             "distinct", "order-read", setup=ORDERED),
        case("order-scalar", "SELECT (SELECT DISTINCT c FROM s ORDER BY g);", (DISTINCT, FIRST_ROW), "subquery",
             "order-read", setup=ORDERED),
        case("order-in-limit", "SELECT 1 IN (SELECT DISTINCT c FROM s ORDER BY g LIMIT 1);",
             (DISTINCT, IN_SUBQUERY, LIMIT), "subquery",
             "order-read", setup=ORDERED),
        case("order-derived-limit", "SELECT c FROM (SELECT DISTINCT c FROM s ORDER BY g) LIMIT 1;", (DISTINCT, LIMIT),
             "derived-source", "order-read", setup=ORDERED),
        case("order-insert-select", "INSERT INTO u(c) SELECT DISTINCT c FROM s ORDER BY g; SELECT rowid, c FROM u;",
             (DISTINCT,), "insert-select", "order-read", setup=ORDERED + " CREATE TABLE u(c INTEGER);"),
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
