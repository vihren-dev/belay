"""SQL cases for results of derived tables, common tables, views and compound queries."""

from conformance.authored_compound import UNION
from conformance.authored_parameters import ParameterCase, integer, records as parameter_records
from conformance.authored_permitted_results import (
    DISTINCT, DISTINCT_COLLATION, FIRST_ROW, GROUP_CONCAT, GROUP_DISTINCT, GROUP_SORT, LIMIT,
    MAX, SUM_OVERFLOW, SUM_PAIR,
)
from conformance.authored_queries import QueryCase, records as query_records
from conformance.case_format import Json

NUMBERS = "CREATE TABLE t(x INTEGER PRIMARY KEY); INSERT INTO t VALUES (1),(2),(3),(4);"
"""The integer primary key gives the table scan and the view sort the same ascending keys."""
NOCASE = "CREATE TABLE t(x TEXT COLLATE NOCASE); "
"""The collation equates the two spellings of a."""
MIXED = NOCASE + "INSERT INTO t VALUES ('a'),('A');"
"""Two equivalent values with different visible text."""


def definitions() -> list[QueryCase]:
    """Return window cases for derived tables, common tables and views, then the UNION,
    concatenation and refusal controls."""
    cases = []
    for name, child_limit, outer_limit in (("limit", 2, ""), ("two-limits", 3, " LIMIT 2")):
        inner = f"SELECT x FROM t LIMIT {child_limit}"
        derived = f"SELECT x FROM ({inner})"
        common = "SELECT x FROM v"
        if outer_limit:
            derived = f"SELECT x FROM ({derived}{outer_limit})"
            common = f"SELECT x FROM ({common}{outer_limit})"
        for form, setup, sql in (
            ("derived", NUMBERS, derived),
            ("cte", NUMBERS, f"WITH v AS ({inner}) {common}"),
            ("view", NUMBERS + f" CREATE VIEW v AS {inner};", f"SELECT x FROM v ORDER BY x{outer_limit}"),
        ):
            cases.append(QueryCase(f"nested-{name}-{form}", setup, sql + ";",
                                   (LIMIT,), (form, "limit")))
    return cases + [
        QueryCase("nested-union-certain", NOCASE + "INSERT INTO t VALUES ('a'),('a');",
                  "SELECT x FROM t UNION SELECT 'a';", (UNION,), ("compound", "nocase")),
        QueryCase("nested-ordered-concat",
                  "CREATE TABLE t(id INTEGER,x INTEGER); INSERT INTO t VALUES (1,3),(2,1),(3,2),(4,1);",
                  "SELECT group_concat(id) FROM (SELECT id,x FROM t ORDER BY x);",
                  (GROUP_CONCAT,), ("derived", "group_concat")),
        *control_cases(),
    ]


def control_cases() -> list[QueryCase]:
    """Check each admission test, the uncertain sum ending and an expression subquery."""
    return [
        QueryCase("nested-control-union-spelling", MIXED, "SELECT x FROM t UNION SELECT 'a';",
                  (UNION,), ("compound", "nocase")),
        QueryCase("nested-control-distinct-order", GROUP_SORT,
                  f"SELECT group_concat(k) FROM ({GROUP_DISTINCT});",
                  (DISTINCT, MAX, GROUP_CONCAT), ("derived", "distinct")),
        QueryCase("nested-control-set-window",
                  "CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (3),(2),(1);",
                  "SELECT * FROM (SELECT x FROM t UNION SELECT x FROM t LIMIT 2);",
                  (UNION, LIMIT), ("compound", "limit")),
        QueryCase("nested-control-sum-ending",
                  "CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (9223372036854775807),(-1),(1);",
                  "SELECT * FROM (SELECT sum(x) FROM t);", (SUM_OVERFLOW,), ("derived", "sum")),
        QueryCase("nested-control-expression", MIXED, "SELECT (SELECT DISTINCT x FROM t);",
                  (DISTINCT, DISTINCT_COLLATION, FIRST_ROW), ("subquery", "distinct")),
    ]


def bound_cases() -> list[ParameterCase]:
    """Demand or skip an ungrouped sum that overflows in both orders."""
    demanded = "SELECT * FROM (SELECT sum(x) FROM s) LIMIT ?"
    return [ParameterCase(f"nested-sum-limit-{limit}", SUM_PAIR, sql + ";", (SUM_OVERFLOW, LIMIT),
                          ("derived", "parameter"), ((integer(limit),),))
            for limit, sql in [(1, demanded), (0, f"SELECT * FROM ({demanded})")]]


def record(case: QueryCase | ParameterCase) -> dict[str, Json]:
    """Acquire one statement and its parameter bindings with the native recorder."""
    if isinstance(case, ParameterCase):
        return {**parameter_records([case])[0], "part": "nested-results"}
    return query_records([case], part="nested-results")[0]


def records() -> list[dict[str, Json]]:
    """Acquire the SELECT and bound-parameter cases for corpus 60."""
    return [record(case) for case in [*definitions(), *bound_cases()]]
