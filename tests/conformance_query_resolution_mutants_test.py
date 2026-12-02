"""Query-resolution mutants detect removed prepare errors through authored queries.

The resolver owner contains this measurement so the query and resolver owners each stay
within their aggregate limit after comparison, evaluation, key and conflict groups split.
"""

from pathlib import Path
from types import ModuleType

import pytest

from conformance import authored_queries, query_mutants
from conformance.mutation_edits import source_edits
from tests.mutant_sets import Mutants, Targets, measure_set, mutant_groups

pytestmark = [pytest.mark.integration, pytest.mark.conformance, pytest.mark.requires_mutant_base, pytest.mark.requires_lean,
              pytest.mark.requires_native("translation-program", "sqlite3")]


RESOLUTION_BATCH = 2
"""Maximum resolution builds per test. The previous mixed group took up to 230 seconds."""

RESOLUTION_NAMES = tuple(name for name, mutant in query_mutants.MUTANTS.items()
                         if source_edits(mutant)[0][0] in query_mutants.RESOLUTION_SOURCES)
"""Query edits in the model files that resolve SELECT expressions and table references."""


@pytest.mark.parametrize(("cases", "group"),
                         mutant_groups(authored_queries, query_mutants, RESOLUTION_NAMES,
                                       RESOLUTION_BATCH))
def test_every_query_resolution_mutant_changes_a_verdict(
        runtime_root: Path, cases: ModuleType, group: tuple[Mutants, Targets]) -> None:
    """The authored query cases detect removed prepare errors in query resolution."""
    measure_set(runtime_root, [cases], [group])
