"""Unit tests for the structural and declaration-DAG audit helpers in this folder."""

from __future__ import annotations

from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from concept_strata import is_example_module, natural_seed  # noqa: E402
from graph_metrics import propagation_cost, tarjan_sccs, team_of  # noqa: E402
from verify_concept_dag import ExportedDecl, partition_declarations  # noqa: E402


def make_decl(name: str, module: str, refs: list[str]) -> ExportedDecl:
    """Build a synthetic exported declaration record for `partition_declarations` tests."""
    return {
        "name": name,
        "displayName": name,
        "module": module,
        "kind": "definition",
        "internal": False,
        "selection": [0, 0, 0, 5],
        "typeReferences": refs,
        "bodyReferences": [],
    }


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_tarjan_sccs_and_propagation_cost_on_cycle_and_dag() -> None:
    """`graph_metrics.tarjan_sccs` and `propagation_cost` separate a 2-node cycle from a sink."""
    nodes = ["A", "B", "C"]
    edges = {"A": ["B"], "B": ["A", "C"], "C": []}
    sccs = tarjan_sccs(nodes, edges)
    assert ["C"] in sccs
    assert ["A", "B"] in sccs
    # A reaches {A,B,C} (3), B reaches {A,B,C} (3), C reaches {C} (1): 7 / 9 = 77.8%.
    assert propagation_cost(set(nodes), edges) == 77.8
    assert team_of(("Queries", "Steps", "Finders", "Block.lean")) == "Queries/Steps"


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_example_classification_and_strata_seeds() -> None:
    """`concept_strata.is_example_module` and `natural_seed` classify examples, codecs and expressions."""
    assert is_example_module("Belay.Sqlite.Model.Bags.BagExamples")
    assert is_example_module("Belay.Sqlite.Model.Values.Json.ExampleSupport")
    assert not is_example_module("Belay.Sqlite.Model.Queries.Evaluation.ExprEval")
    assert natural_seed("x", "Belay.Sqlite.Model.Frontend.Codecs.Codec") == 11
    assert natural_seed("x", "Belay.Sqlite.Model.Queries.Evaluation.ExprEval") == 6
    assert natural_seed("x", "Belay.Sqlite.Model.Frontend.Codecs.StatementAttr") == 7


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_partition_declarations_accepts_downward_edges_and_rejects_upward_anchor_path() -> None:
    """`verify_concept_dag.partition_declarations` assigns strata monotonically and fails when a lower
    domain anchor depends on a higher domain anchor."""
    val = "Belay.Sqlite.Model.Value"
    cat = "Belay.Sqlite.Model.Catalog"
    decls = {
        val: make_decl(val, "Belay.Sqlite.Model.Shared.Values.Declarations", []),
        cat: make_decl(cat, "Belay.Sqlite.Model.Shared.Catalog.Catalog", [val]),
    }
    levels = partition_declarations(decls, {val: [], cat: [val]})
    assert levels == {val: 3, cat: 5}

    bad_decls = {
        val: make_decl(val, "Belay.Sqlite.Model.Shared.Values.Declarations", [cat]),
        cat: make_decl(cat, "Belay.Sqlite.Model.Shared.Catalog.Catalog", []),
    }
    with pytest.raises(ValueError, match="Cross-concept cycle"):
        partition_declarations(bad_decls, {val: [cat], cat: []})
