"""The measurement of mutant tables over authored cases, shared by the mutant tests.

The scheduled owners in `tests/nix_mutant_suites.json` contain only their own test files
and inputs. This module is an input of each, so no test file imports another.
"""

from collections.abc import Iterable, Mapping
from itertools import batched
from pathlib import Path
from types import ModuleType
from typing import TYPE_CHECKING

import pytest

from conformance.native_replay import prepare
from conformance.sql_text import runtime_translator
from conformance.resolve_mutants import measure
from conformance.mutation_edits import Mutation

if TYPE_CHECKING:
    from _pytest.mark.structures import ParameterSet

ROOT = Path(__file__).resolve().parents[1]
"""The repository root, which holds the packages that each mutant copies."""


Mutants = Mapping[str, Mutation]
"""A mutant table of single source edits and explicitly grouped logical faults."""
Targets = dict[str, tuple[str, ...]]
"""The target cases of each mutant."""


def mutant_groups(cases: ModuleType, table: ModuleType, names: Iterable[str], size: int,
                  label: str = "") -> list["ParameterSet"]:
    """Build disjoint pytest parameters with at most size mutant builds per item.

    Use the original target mapping for each selected edit. An unsplit group can keep its label.
    """
    parameters: list[ParameterSet] = []
    for group in batched(names, size):
        mutants = {name: table.MUTANTS[name] for name in group}
        targets = {name: table.TARGETS[name] for name in group}
        parameters.append(pytest.param(cases, (mutants, targets), id=label or "+".join(group)))
    return parameters


def measure_set(runtime_root: Path, modules: list[ModuleType], tables: list[tuple[Mutants, Targets]]) -> None:
    """Every target case of the mutant tables, recorded natively from the case modules, agrees
    with the unchanged model, and every mutant changes the verdict of its target case. Only the
    target cases are recorded and classified: the coverage test kernel-checks every case."""
    mutants: dict[str, Mutation] = {}
    targets: Targets = {}
    for table, table_targets in tables:
        assert not set(table) & set(mutants), "mutant names must be unique"
        mutants |= table
        targets |= table_targets
    wanted = {name for names in targets.values() for name in names}
    translator = runtime_translator(runtime_root)
    cases = []
    for module in modules:
        for record in module.records([case for case in module.definitions() if case.name in wanted]):
            case, answer = prepare(record, translator)
            assert case is not None, (record["name"], answer)
            cases.append(case)
    result = measure(cases, ROOT, runtime_root, mutants, targets)
    assert set(result) == set(mutants)
    survivors = [name for name, item in result.items() if not item["killed"]]
    assert not survivors, f"mutants that no case notices (add a case for each): {survivors}"
