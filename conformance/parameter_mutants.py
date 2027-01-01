"""Mutants of parameters (ADR 0019, slice 1; plans/20261023-parameters.task.md).

The optional audit checks two changes to parameter handling. The
`parameter-no-affinity` case and `resolveOperand_arm_parameter` cover
parameter affinity directly.
"""

from conformance.resolve_mutants import DOMAIN, SQLITE

TERMS = DOMAIN + "Resolution/Select/Aggregates.lean"
"""The result column that an `ORDER BY` or `GROUP BY` term names."""
WINDOW = SQLITE + "Query/Eval/QueryOperations.lean"
"""The integer that SQLite reads from a bound `LIMIT` or `OFFSET` value."""

MUTANTS: dict[str, tuple[str, str, str]] = {
    "order_by_parameter_column": (TERMS,
        "  | .identifier name _ => (aliasIndex names name).map .ok\n"
        "  | term@.null | term@(.numeric _) | term@(.string _) | term@(.blob _) | term@(.parameter _) | term@(.currentTime _)",
        "  | .identifier name _ => (aliasIndex names name).map .ok\n"
        "  | .parameter number => some (if 1 ≤ number ∧ number ≤ names.length then .ok (number - 1) else .error ())\n"
        "  | term@.null | term@(.numeric _) | term@(.string _) | term@(.blob _) | term@(.currentTime _)"),
    "limit_accepts_fraction": (WINDOW,
        "  | .null | .real _ | .text _ | .blob _ => none",
        "  | .real bits => match castValue .integer (.real bits) with\n"
        "    | .integer whole => some whole\n"
        "    | .null | .real _ | .text _ | .blob _ => none\n"
        "  | .null | .text _ | .blob _ => none"),
}
"""Each mutant: the file under `packages/`, the exact text it changes, and the replacement.
One treats `ORDER BY ?` as a column number. The other accepts a fractional real
for `LIMIT ?` by truncating it."""

TARGETS: dict[str, tuple[str, ...]] = {
    "order_by_parameter_column": ("parameter-order-by",),
    "limit_accepts_fraction": ("parameter-limit-refused-fraction",),
}
"""The authored case of `conformance.authored_parameters` that each mutant changes."""

GUARDS: dict[str, str] = {
    "order_by_parameter_column": "rule:namedResult",
    "limit_accepts_fraction": "rule:windowInteger",
}
"""What each mutant guards: `rule:` and the Lean declaration of its file that the mutant
changes. `conformance.mutant_guards` checks every entry."""
