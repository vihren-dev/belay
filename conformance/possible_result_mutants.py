"""Mutants of the results that SQLite may give (ADR 0018, slice 6).

The task of slice 6 lists the changes that the conformance suite must notice. Each mutant is
one text change in a copy of the model, which `conformance.resolve_mutants.measure` builds and
runs against its target case of `conformance.authored_possible_results`.
"""

from conformance.resolve_mutants import SQLITE

RESULTS = SQLITE + "Queries/Evaluation/PossibleResults.lean"
"""The results that SQLite may give for a query, and the order of its tie groups."""

WINDOW = SQLITE + "Bags/WindowResults.lean"
"""The results of `OFFSET` and `LIMIT` over the tie groups of a query."""

CUT = "        (Bag.subBagsOf (min (n + 1) (g.length - skip)) g).flatMap fun kept =>"
"""The choices of the rows that a `LIMIT` keeps from a group that it cuts."""

MUTANTS: dict[str, tuple[str, str, str]] = {
    "ignores_offset": (RESULTS,
        "  (Bags.Ranked.windowResults query.offset query.limit (query.tieGroupRows context rows)).map Bags.Ranked.canon",
        "  (Bags.Ranked.windowResults 0 query.limit (query.tieGroupRows context rows)).map Bags.Ranked.canon"),
    "only_first_choice": (WINDOW, CUT,
        "        [Bag.ofList ((g.drop skip).take (n + 1))].flatMap fun kept =>"),
    "one_row_too_many": (WINDOW, CUT,
        "        (Bag.subBagsOf (min (n + 2) (g.length - skip)) g).flatMap fun kept =>"),
    "desc_not_reversed": (RESULTS,
        "  (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) first.2 second.2).isLE",
        "  (compareSort (query.orderBy.map fun term => (false, term.collation)) first.2 second.2).isLE"),
}
"""Each mutant: the file under `packages/`, the exact text it changes, and the replacement.
The names follow the list in the task of slice 6: results that ignore `OFFSET`, a `LIMIT` that
keeps only the first rows of a group that it cuts, a `LIMIT` that keeps one row too many of
that group, and an order of the groups that `DESC` does not reverse."""

TARGETS: dict[str, tuple[str, ...]] = {
    "ignores_offset": ("ties-offset",),
    "only_first_choice": ("index-order",),
    "one_row_too_many": ("ties-limit",),
    "desc_not_reversed": ("ties-desc",),
}
"""The authored case of `conformance.authored_possible_results` that each mutant changes."""

GUARDS: dict[str, str] = {
    "ignores_offset": "rule:Query.possibleResults",
    "only_first_choice": "rule:windowResults",
    "one_row_too_many": "rule:windowResults",
    "desc_not_reversed": "rule:Query.recordOrder",
}
"""What each mutant guards: `rule:` and the Lean declaration of its file that the mutant
changes. `conformance.mutant_guards` checks every entry."""
