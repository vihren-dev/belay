"""Unit tests for the structural and declaration-DAG audit helpers in this folder."""

from __future__ import annotations

from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from concept_strata import (  # noqa: E402
    ExportedDecl,
    ExportedModule,
    is_example_module,
    natural_seed,
    partition_declarations,
)
from graph_metrics import lean_string_hash, propagation_cost, tarjan_sccs, team_of  # noqa: E402
from verify_concept_dag import verify_exported_sources  # noqa: E402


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
    assert propagation_cost(set(nodes), edges) == 77.8
    assert team_of(("Queries", "Steps", "Finders", "Block.lean")) == "Queries/Steps"


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_example_classification_and_strata_seeds() -> None:
    """`concept_strata.is_example_module` and `natural_seed` classify examples, codecs, traversals and resolvers."""
    assert is_example_module("Belay.Sqlite.Model.Bags.BagExamples")
    assert is_example_module("Belay.Sqlite.Model.Values.Json.ExampleSupport")
    assert not is_example_module("Belay.Sqlite.Model.Queries.Evaluation.ExprEval")
    assert natural_seed("x", "Belay.Sqlite.Model.Frontend.Codecs.Codec") == 11
    assert natural_seed("x", "Belay.Sqlite.Model.Queries.Evaluation.ClockReads") == 4
    assert natural_seed("x", "Belay.Sqlite.Model.Queries.Evaluation.ExprEval") == 6
    assert natural_seed("Belay.Sqlite.Model.resolveBodySelect", "Belay.Sqlite.Model.Schema.Triggers.TriggerStatements") == 7
    assert natural_seed("x", "Belay.Sqlite.Model.Schema.Dispatch.StatementArms") == 7


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_partition_declarations_accepts_downward_edges_and_rejects_upward_anchor_path() -> None:
    """`concept_strata.partition_declarations` assigns strata monotonically and fails when a lower
    domain anchor depends on a higher domain anchor."""
    val = "Belay.Sqlite.Model.Value"
    cat = "Belay.Sqlite.Model.Catalog"
    decls = {
        val: make_decl(val, "Belay.Sqlite.Model.Shared.Values.Declarations", []),
        cat: make_decl(cat, "Belay.Sqlite.Model.Shared.Catalog.Catalog", [val]),
    }
    assert partition_declarations(decls, {val: [], cat: [val]}) == {val: 3, cat: 5}

    bad_decls = {
        val: make_decl(val, "Belay.Sqlite.Model.Shared.Values.Declarations", [cat]),
        cat: make_decl(cat, "Belay.Sqlite.Model.Shared.Catalog.Catalog", []),
    }
    with pytest.raises(ValueError, match="Cross-concept cycle"):
        partition_declarations(bad_decls, {val: [cat], cat: []})


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_verify_exported_sources_rejects_stale_hash_even_when_live_file_matches(tmp_path: Path) -> None:
    """`verify_exported_sources` rejects both a stale export-time `sourceHash` (when the live file
    matches the snapshot) and a live source file whose bytes differ from the snapshot."""
    compiled_root = tmp_path / "compiled"
    snap_root = tmp_path / "snap"
    compiled_file = compiled_root / "Belay/Sqlite/Model/Bags.lean"
    snap_file = snap_root / "Belay/Sqlite/Model/Bags.lean"
    compiled_file.parent.mkdir(parents=True)
    snap_file.parent.mkdir(parents=True)
    source_v1 = "def x : Nat := 1\n"
    compiled_file.write_text(source_v1)
    snap_file.write_text(source_v1)
    good_hash = lean_string_hash(source_v1)
    mods: list[ExportedModule] = [
        {"name": "Belay.Sqlite.Model.Bags", "imports": [], "source": str(compiled_file), "sourceHash": good_hash},
    ]
    root_str, paths = verify_exported_sources(mods, snap_root)
    assert root_str == str(compiled_root)
    assert paths == {"Belay.Sqlite.Model.Bags": compiled_file}

    # Live file still matches snapshot, but export-time sourceHash came from a different revision.
    stale_mods: list[ExportedModule] = [
        {
            "name": "Belay.Sqlite.Model.Bags",
            "imports": [],
            "source": str(compiled_file),
            "sourceHash": lean_string_hash("def x : Nat := 99\n"),
        },
    ]
    with pytest.raises(ValueError, match="Export-time sourceHash mismatch"):
        verify_exported_sources(stale_mods, snap_root)

    # Export-time hash matches snapshot, but live file at `source` was modified afterward.
    compiled_file.write_text("def x : Nat := 2\n")
    with pytest.raises(ValueError, match="Compiled source mismatch"):
        verify_exported_sources(mods, snap_root)
