"""SQL inputs for scalar and IN subqueries that can read either row of a tie."""

from conformance.authored_permitted_results import LIMIT
from conformance.authored_queries import QueryCase, records as query_records
from conformance.authored_subqueries import CORRELATED, FIRST_ROW, IN_MATRIX, NO_ROW
from conformance.case_format import Json

PART = "expression-results"
"""The corpus part for scalar and IN reads of tied literal rows."""


def definitions() -> list[QueryCase]:
    """Exercise each reader with a tied first row, then with repeated and absent outer keys."""
    source = "(SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1)"
    tied = f"SELECT v FROM {source} ORDER BY k"
    matched = f"SELECT v FROM {source} WHERE k=o.g ORDER BY k"
    outer = "CREATE TABLE o(g INTEGER); INSERT INTO o VALUES(1),(2),(1);"
    return [
        QueryCase("expression-tie-scalar", "", f"SELECT ({tied});",
                  (FIRST_ROW,), ("scalar", "tie")),
        QueryCase("expression-tie-in", "", f"SELECT 3 IN ({tied} LIMIT 1);",
                  (IN_MATRIX, LIMIT), ("in", "tie", "limit")),
        QueryCase("expression-tie-correlated-scalar", outer, f"SELECT o.g,({matched}) FROM o;",
                  (FIRST_ROW, NO_ROW, CORRELATED), ("scalar", "tie", "correlated")),
        QueryCase("expression-tie-correlated-in", outer, f"SELECT o.g,3 IN ({matched} LIMIT 1) FROM o;",
                  (IN_MATRIX, LIMIT, CORRELATED), ("in", "tie", "limit", "correlated")),
    ]


def records() -> list[dict[str, Json]]:
    """Record all four expression readers with native SQLite."""
    return query_records(definitions(), part=PART)
