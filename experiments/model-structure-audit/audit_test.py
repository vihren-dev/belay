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
    is_statement_resolver_definition,
    natural_seed,
)
from graph_metrics import lean_string_hash, propagation_cost, tarjan_sccs, team_of  # noqa: E402
from partition_diagnostics import concept_code_sizes, partition_declarations, partition_moves, partition_slack  # noqa: E402
from verify_concept_dag import verify_exported_sources  # noqa: E402

PINNED_LEAN_HASH_LF = "12351372407611682612"
"""Lean 4.34.1 `toString (hash "def x : Nat := 1\\n".crlfToLf)` output."""
PINNED_LEAN_HASH_LONE_CR = "14571197649837509058"
"""Lean 4.34.1 `toString (hash "def x : Nat := 1\\r-- cr\\r\\n".crlfToLf)` output (preserving lone `\\r`)."""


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
    """`is_example_module`, `is_statement_resolver_definition`, and `natural_seed` classify unanchored
    statement resolvers in `Resolution` (7) while keeping script/execution resolvers in `Execution` (10)."""
    assert is_example_module("Belay.Sqlite.Model.Bags.BagExamples")
    assert is_example_module("Belay.Sqlite.Model.Values.Json.ExampleSupport")
    assert not is_example_module("Belay.Sqlite.Model.Queries.Evaluation.ExprEval")
    assert is_statement_resolver_definition("Belay.Sqlite.Model.resolveRaiseSelect", "definition")
    assert not is_statement_resolver_definition("Belay.Sqlite.Model.resolveFrom", "definition")
    assert not is_statement_resolver_definition("Belay.Sqlite.Model.resolvedStepOutput", "definition")
    assert not is_statement_resolver_definition("Belay.Sqlite.Model.resolvedStepOutput_query_source.match_3", "definition")
    assert not is_statement_resolver_definition("Belay.Sqlite.Model.resolveStatement_begin", "theorem")
    assert natural_seed("x", "Belay.Sqlite.Model.Frontend.Codecs.Codec") == 11
    assert natural_seed("x", "Belay.Sqlite.Model.Queries.Evaluation.ClockReads") == 4
    assert natural_seed("x", "Belay.Sqlite.Model.Queries.Evaluation.ExprEval") == 6
    assert natural_seed("Belay.Sqlite.Model.resolveRaiseSelect", "Belay.Sqlite.Model.Schema.Triggers.TriggerStatements") == 7
    assert natural_seed("Belay.Sqlite.Model.resolveFrom", "Belay.Sqlite.Model.Schema.Dispatch.Resolve") == 10
    assert natural_seed(
        "Belay.Sqlite.Model.resolvedStepOutput_query_source.match_3",
        "Belay.Sqlite.Model.Programs.Scripts.QueryOutputFacts",
    ) == 10
    assert natural_seed("x", "Belay.Sqlite.Model.Shared.Resolved.PrepareErrors") == 7
    assert natural_seed("x", "Belay.Sqlite.Model.Schema.Dispatch.NestedDispatch") == 8
    assert natural_seed("x", "Belay.Sqlite.Model.Schema.Dispatch.StatementArms") == 7
    with pytest.raises(ValueError, match="matches no explicit concept seed rule"):
        natural_seed("x", "Belay.Sqlite.Model.Unclassified.Foo")


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_partition_diagnostics_reports_moves_slack_and_proportional_sizes() -> None:
    """`partition_diagnostics` counts forced moves, mixed files, positive slack, and split line totals."""
    val = "Belay.Sqlite.Model.Value"
    cat = "Belay.Sqlite.Model.Catalog"
    forced_low = "Belay.Sqlite.Model.Mutations.HelperUsedByValue"
    slack_high = "Belay.Sqlite.Model.Mutations.HighHelperWithSlack"
    mixed_mod = "Belay.Sqlite.Model.Schema.Writes.MixedHelpers"
    decls = {
        val: make_decl(val, "Belay.Sqlite.Model.Shared.Values.Declarations", [forced_low]),
        cat: make_decl(cat, "Belay.Sqlite.Model.Shared.Catalog.Catalog", [val]),
        forced_low: make_decl(forced_low, mixed_mod, []),
        slack_high: make_decl(slack_high, mixed_mod, [val]),
    }
    adj = {val: [forced_low], cat: [val], forced_low: [], slack_high: [val]}
    levels = partition_declarations(decls, adj)
    assert levels == {val: 3, cat: 5, forced_low: 3, slack_high: 9}
    moves = partition_moves(decls, levels)
    slack = partition_slack(decls, adj, levels)
    sizes = concept_code_sizes(decls, levels, {
        "Belay.Sqlite.Model.Shared.Values.Declarations": 700,
        "Belay.Sqlite.Model.Shared.Catalog.Catalog": 351,
        mixed_mod: 400,
    })
    assert moves["movedAuthored"] == 1 and moves["loweredAuthored"] == 1
    assert moves["mixedSourceFiles"] == 1
    assert slack["aboveLowestAuthored"] == 2  # forced_low (3 > 1) and slack_high (9 > 3)
    assert sizes[3] == {"estimatedCodeLines": 900, "minFilesAt350": 3}
    assert sizes[5] == {"estimatedCodeLines": 351, "minFilesAt350": 2}
    assert sizes[9] == {"estimatedCodeLines": 200, "minFilesAt350": 1}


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
def test_verify_exported_sources_checks_pinned_lean_hashes_lone_cr_and_mismatches(tmp_path: Path) -> None:
    """`verify_exported_sources` matches pinned Lean 4.34.1 hashes (including lone `\\r`) and rejects
    both stale export-time `sourceHash` records and mutated live source files."""
    compiled_root = tmp_path / "compiled"
    snap_root = tmp_path / "snap"
    compiled_file = compiled_root / "Belay/Sqlite/Model/Bags.lean"
    snap_file = snap_root / "Belay/Sqlite/Model/Bags.lean"
    compiled_file.parent.mkdir(parents=True)
    snap_file.parent.mkdir(parents=True)

    source_v1 = b"def x : Nat := 1\n"
    compiled_file.write_bytes(source_v1)
    snap_file.write_bytes(source_v1)
    assert lean_string_hash(source_v1.decode("utf-8")) == PINNED_LEAN_HASH_LF
    mods: list[ExportedModule] = [
        {"name": "Belay.Sqlite.Model.Bags", "imports": [], "source": str(compiled_file), "sourceHash": PINNED_LEAN_HASH_LF},
    ]
    root_str, paths = verify_exported_sources(mods, snap_root)
    assert root_str == str(compiled_root)
    assert paths == {"Belay.Sqlite.Model.Bags": compiled_file}

    # Matching raw bytes containing both a lone `\r` and a `\r\n` pair must match Lean's `crlfToLf` hash.
    source_lone_cr = b"def x : Nat := 1\r-- cr\r\n"
    compiled_file.write_bytes(source_lone_cr)
    snap_file.write_bytes(source_lone_cr)
    lone_cr_mods: list[ExportedModule] = [
        {
            "name": "Belay.Sqlite.Model.Bags",
            "imports": [],
            "source": str(compiled_file),
            "sourceHash": PINNED_LEAN_HASH_LONE_CR,
        },
    ]
    assert verify_exported_sources(lone_cr_mods, snap_root)[1] == {"Belay.Sqlite.Model.Bags": compiled_file}

    # Live file still matches snapshot, but export-time sourceHash came from a different revision.
    with pytest.raises(ValueError, match="Export-time sourceHash mismatch"):
        verify_exported_sources(mods, snap_root)

    # Export-time hash matches snapshot, but live file at `source` was modified afterward.
    compiled_file.write_bytes(source_v1)
    with pytest.raises(ValueError, match="Compiled source mismatch"):
        verify_exported_sources(lone_cr_mods, snap_root)
