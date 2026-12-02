"""Query, key, alias and conflict mutants detect changed model rules through authored cases.

Each measurement records its targets with native SQLite, requires the base model to agree,
and checks that every mutant changes a verdict. The query owner is separate from query
resolution, resolver and rebuild measurements because the combined suite exceeded its 2,700-second
hosted limit. Small groups keep the builds of independent
mutants within the per-test deadline. The ownership inventory is
`tests/nix_suites.json`; all owners retain the same harness and deadlines.
"""

from collections.abc import Callable, Iterator
from pathlib import Path
from types import ModuleType
from typing import TYPE_CHECKING

import pytest

from conformance import (algorithm_mutants, alias_mutants, authored_algorithms, authored_aliases,
                         authored_keys, authored_queries, authored_upserts, key_mutants,
                         query_mutants, upsert_mutants)
from conformance.mutation_edits import source_edits
from tests.mutant_sets import Mutants, Targets, measure_set, mutant_groups

if TYPE_CHECKING:
    from _pytest.mark.structures import ParameterSet

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.requires_mutant_base, pytest.mark.requires_lean,
              pytest.mark.requires_native("translation-program", "sqlite3")]

AGGREGATE_GUARDS = {"rule:Aggregate.eval", "rule:extremum", "rule:queryGroups"}
"""Aggregate evaluation is measured separately from ordering and windowing."""


def query_mutant_table(selected: Callable[[str], bool]) -> tuple[Mutants, Targets]:
    """The query mutants of `conformance.query_mutants` whose edited model file satisfies
    `selected`, with their original target mappings."""
    mutants = {name: mutant for name, mutant in query_mutants.MUTANTS.items()
               if selected(source_edits(mutant)[0][0])}
    return mutants, {name: query_mutants.TARGETS[name] for name in mutants}


@pytest.mark.parametrize("null_operator", [True, False], ids=["null-operator", "representations"])
def test_every_comparison_mutant_changes_a_verdict(runtime_root: Path, null_operator: bool) -> None:
    """The authored query cases notice every changed rule of the comparison of two values
    (the mutants of `conformance.query_mutants` in `Comparison.lean`)."""
    mutants, targets = query_mutant_table(
        lambda path: path in (query_mutants.COMPARISON, query_mutants.OPERATORS))
    selected = {name: mutant for name, mutant in mutants.items()
                if (query_mutants.GUARDS[name] == "rule:Comparison.apply") == null_operator}
    measure_set(runtime_root, [authored_queries], [(selected, {name: targets[name] for name in selected})])


ALIAS_BATCH = 2
"""Maximum alias builds per test. Five rowid alias mutants together took up to 232 seconds."""

ALGORITHM_BATCH = 3
"""Maximum algorithm builds per test. Ten builds in one test took up to 270 seconds."""


def query_groups() -> Iterator["ParameterSet"]:
    """Group query edits by the model rule, keeping the aggregate controls together."""
    aggregates = []
    for name, mutant in query_mutants.MUTANTS.items():
        path = source_edits(mutant)[0][0]
        if path in (query_mutants.COMPARISON, query_mutants.OPERATORS):
            continue
        if path in query_mutants.RESOLUTION_SOURCES:
            continue
        if query_mutants.GUARDS[name] in AGGREGATE_GUARDS:
            aggregates.append(name)
        else:
            yield from mutant_groups(authored_queries, query_mutants, [name], 1)
    yield from mutant_groups(authored_queries, query_mutants, aggregates,
                             len(aggregates), "aggregates")


@pytest.mark.parametrize(("cases", "group"), [
    *query_groups(),
    *mutant_groups(authored_keys, key_mutants, key_mutants.MUTANTS,
                   len(key_mutants.MUTANTS), "keys"),
    *mutant_groups(authored_aliases, alias_mutants, alias_mutants.MUTANTS, ALIAS_BATCH),
    *mutant_groups(authored_upserts, upsert_mutants, upsert_mutants.MUTANTS,
                   len(upsert_mutants.MUTANTS), "upsert"),
    *mutant_groups(authored_algorithms, algorithm_mutants, algorithm_mutants.MUTANTS,
                   ALGORITHM_BATCH),
])
def test_each_query_mutant_changes_a_verdict(
        runtime_root: Path, cases: ModuleType, group: tuple[Mutants, Targets]) -> None:
    """The authored queries, key, alias and conflict cases detect every edit of their model rules.
    The resolution suite covers the edits to name and clause resolution."""
    measure_set(runtime_root, [cases], [group])
