"""The main theorems of the model's bag, certificate and query step modules use only the standard
axioms of Lean's logic.

The module `Belay.Sqlite.Model.Bags` gives the meaning of query results as bags, and the module
`Belay.Sqlite.Model.Certificates` composes steps that choose with the laws that connect each step
with its meaning. The query steps of `Belay.Sqlite.Model.Queries.Steps` and the exact test for the
overflow of SUM are steps and tests of this kind. Their proofs must not depend on `sorryAx`, on
native evaluation (`Lean.ofReduceBool`) or on another axiom outside `ALLOWED_AXIOMS`. The kernel
test prints the axioms of each theorem of `AUDITED_THEOREMS` against the built model package and
checks each report by the name of its theorem. The unit tests check
that the audit rejects a forbidden axiom and a missing report.
"""

from collections.abc import Sequence
import os
from pathlib import Path
import re

import pytest

from tests.runtime_fixtures import require_file
from tests.runtime_support import run_command

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
"""The axioms that a theorem of the bag or the certificate module may use: the standard axioms of
Lean's logic."""

AUDITED_THEOREMS = tuple(f"Belay.Sqlite.Model.Bags.{name}" for name in (
    "Bag.filter_filter", "Bag.map_map", "Bag.filter_map", "Bag.filter_append", "Bag.map_append",
    "Bag.append_comm", "Bag.append_assoc", "Bag.card_filter_le", "Bag.filter_product",
    "Bag.card_product", "Bag.arrange_nonempty", "Bag.map_arrange_of_perm",
    "Bag.exists_perm_of_perm_map", "Bag.arrange_map", "Bag.ofList_eq_iff", "Bag.take_iff",
    "Bag.card_take", "Bag.take_of_card_le", "Bag.take_take", "Bag.filter_take_not_comm",
    "Bag.aggregate_of_perm", "Bag.take_bind_arrange", "Bag.distinct_deterministic",
    "Bag.distinct_beq_deterministic", "Bag.distinct_ofList_iff", "Bag.ofList_sample",
    "Bag.sample_eq_iff", "stableSort_perm", "stableSort_sorted", "SortOrder.stableSort_eq_of_perm",
    "Ranked.arrange_append", "Ranked.arrange_toBag", "Ranked.arrange_map",
    "Ranked.tieGroups_append", "Ranked.tieGroups_sorted_cons", "Ranked.tieGroups_bags_eq_of_perm",
    "Ranked.rank_deterministic", "Ranked.toBag_rank", "Ranked.rank_arrange_of_all_tie",
    "Ranked.observe_rank_trivial", "Ranked.window_arrange", "Ranked.card_window",
    "Ranked.card_window_sqlite", "Ranked.card_window_sqlite_ofBag", "Ranked.window_ofBag_iff",
    "Ranked.window_sqlite_ofBag_iff", "Ranked.arrange_canon", "Ranked.canon_canonical",
    "Ranked.eq_of_arrange_eq_of_canonical", "Ranked.arrange_eq_iff_canon",
    "Ranked.arrange_replicate_singletons", "Ranked.arrange_equal_rows", "equivalent_equivalence",
    "equivalent_unordered", "equivalent_pure_iff", "equivalent_but_canonical_results_differ",
    "Ranked.rank_ofList", "Bag.mem_sublistsOfLength", "Bag.mem_subBagsOf",
    "Ranked.window_zero", "Ranked.windowLists_zero", "Ranked.windowResults_zero",
    "Ranked.mem_windowResults", "Ranked.mem_windowResults_sqlite", "Bag.mem_distinctResults",
    "Ranked.arrange_map_ofList", "Ranked.mem_toBag_of_arrange", "Ranked.arrange_rankLists",
    "Ranked.permits_iff", "mem_permutationsOf", "Bag.forall_arrange_ofList_iff",
    "Ranked.forall_arrange_cons_iff", "Bag.flatMap_ofList_ofList", "Bag.product_eq_flatMap",
    "Bag.mapM_apply", "Bag.traverse_ofList", "Bag.traverse_sample", "Bag.pick_map_perm",
    "Bag.filter_same_eq", "Bag.mem_groupBy", "Bag.card_pos_of_mem_groupBy",
    "Bag.groupBy_eq_of_partition", "ND.certain_iff", "ND.certain_bind", "ND.bind_mono",
    "Bag.map_arrange_sample", "Ranked.window_sample", "Bag.mem_filterMap", "Bag.card_filterMap_le",
    "Bag.filterMap_some", "Bag.filterMap_guard", "Bag.filterMap_filterMap", "Bag.map_filterMap",
    "Bag.filterMap_map", "Bag.filterMap_filter", "Bag.filter_filterMap", "Bag.filterMap_append",
    "Bag.take_iff_slice", "Ranked.flatten_windowLists", "Ranked.exists_lists", "Ranked.window_iff",
    "Ranked.tieGroups_sorted_apart", "Ranked.rankLists_apart", "Ranked.rankLists_perm",
    "Ranked.arrangeGroups_ofList", "Ranked.arrangeGroups_self", "Ranked.arrangeGroups_filter",
    "exists_perm_map_eq", "Ranked.exists_lists_map", "Ranked.windowLists_map", "Ranked.window_map",
    "Ranked.exists_sorted_of_arrange_windowLists",
)) + tuple(f"Belay.Sqlite.Model.Certificates.{name}" for name in (
    "Step.lawful_det", "Step.lawful_chain", "Step.lawful_each", "Step.lawful_pair",
    "Step.lawful_all", "Step.lawful_keepInput", "Step.lawful_readBlock", "Step.once_meaning",
    "Step.lawful_once", "CertaintyTest.meaning_eq_sample", "Step.checkWith_sound",
    "Step.checkWith_complete", "search_found", "search_exhausted", "search_stopped",
    "Step.searchWith_found", "Finder.search_found", "Step.lawful_arrange",
    "Step.validEach_arrange_iff", "Step.eq_of_perm_of_allEqual", "Step.lawful_window",
    "Step.window_sample_flatten", "Step.lawful_transport_iff", "Step.lawful_transport",
    "Step.lawful_through_iff", "Step.lawful_through", "Step.lawful_mapOut", "CertaintyTest.arrange",
    "CertaintyTest.chain", "CertaintyTest.each", "CertaintyTest.pair", "CertaintyTest.all",
    "CertaintyTest.once", "CertaintyTest.transport", "CertaintyTest.through",
    "CertaintyTest.mapOut", "Step.lawful_of_sameResults", "CertaintyTest.ofSameResults",
    "Step.all_shown_stepWith", "Step.validAll_map_iff", "Step.validEach_map", "Step.lawful_allMap",
    "CertaintyTest.allMap", "CertaintyTest.or", "Step.lawful_distinct", "Step.lawful_distinctOr",
    "Step.windowLists_same", "Step.rankWindowInto_self", "Step.lawful_rankWindow",
    "Step.lawful_orderTail", "Step.orderTail_flatten", "CertaintyTest.rankWindow_test",
    "CertaintyTest.orderTail_test", "Step.validEach_iff", "Step.rankWindow_meaning",
    "Step.orderTail_meaning_of_test", "Step.classesSingle_iff",
)) + tuple(f"Belay.Sqlite.Model.{name}" for name in (
    "RangeExit.describes_unique", "rangeExit_describes", "rangeExit_eq_iff",
    "sumOf_no_overflow_of_double", "sumOrderTest_describes", "sumOrderTest_eq_some_iff",
    "sumOrderTest_never_of_between",
    "Resolved.Aggregate.sum_fails_describes", "sumFold_of_staysWithin", "sumOf_perm_of_never",
    "sumOf_sumValue_of_always", "Resolved.Aggregate.sum_perm_of_certain",
    "Resolved.Aggregate.avg_total_perm_of_certain", "foldl_add_filter_notNull",
    "Json.groupMembers_filter", "runScriptPermits_index",
    "runScriptPermits_of_output", "runScriptPermits_of_check", "not_runScriptPermits_of_listed",
    "runScriptPermits_iff_meaningPermits", "runScriptPermits_query_iff",
    "Output.ofResults_of_ne_nil", "Output.Shows.isError_endsRun", "runScriptStep_query_meaning",
)) + tuple(f"Belay.Sqlite.Model.Resolved.{name}" for name in (
    "Query.meaning_of_noneFails", "Query.outputOn_of_noneFails", "Query.readinessOn_noneFails", "Query.readinessOn_fails", "Query.certificateFails_of_noneFails",
    "Query.certificateFails_of_fails", "Query.fails_of_overflowOutcome", "Aggregate.fails_arrange",
    "Query.run_fault_mismatch", "Query.readinessWith_ne_refused", "Query.permittedOn_sound",
    "Query.permittedOn_agrees", "Query.permittedOn_of_listable", "queryEffect_eq_error",
    "ofList_sourceRows", "join_toBag", "foldlM_join_toBag", "Query.source_toBag",
    "ofList_joinMatches", "ofList_joinRow", "ofList_unmatchedRight", "ofList_joinRows",
    "joinRows_perm", "joinStep_lawful", "fromStep_lawful", "whereStep_lawful",
    "inExtremumClass_iff", "inExtremumClass_perm", "extremum_inExtremumClass",
    "extremumStep_lawful", "eq_extremum_of_certain", "CertaintyTest.extremumStep",
    "inExtremumClass_iff_compare", "extremum_perm_inExtremumClass", "orderFreeStep_lawful",
    "arrangedStep_lawful", "CertaintyTest.arrangedBy", "CertaintyTest.arrangedWhen",
    "minStep_lawful", "maxStep_lawful", "maxStep_sample", "minStep_valid_arranged",
    "maxStep_valid_arranged", "CallChoice.arrange_perm", "sameResults_arranged",
    "sameResults_orderFree", "memberCheck_iff", "extremumMember_max", "sameResults_extremum",
    "sameResults_min", "sameResults_max", "callStep_lawful", "callStep_sample", "callTest",
    "callStep_meaning_of_test", "concatRows_filter", "readerStep_lawful", "fixedStep_lawful",
    "lookup_keyedEntries", "groupBlock_lawful", "composedGroupStep_lawful", "composedGroupTest",
    "composedGroupStep_run_stepChoice", "stepChoice_valid", "ofStepChoice_valid",
    "groupRecordStep_sameResults", "groupRecordStep_lawful", "groupRecordTest",
    "groupRecordStep_sample", "groupingStep_lawful", "recordsStep_lawful", "recordsTest",
    "recordsStep_run", "BlockCertificate.group_valid", "recordsChoice_valid", "recordsStep_permits",
    "recordsStep_sample", "Query.blockStep_lawful", "Query.blockStep_run",
    "Query.blockStep_valid_iff", "BlockCertificate.blockChoice_valid", "Query.blockTest",
    "Query.blockTest_meaning", "nodup_of_groupsApart", "queryGroups_nodup", "lookup_zip_of_nodup",
    "records_ofRecordsChoice", "BlockCertificate.ofRecordsChoice_valid",
    "BlockCertificate.ofBlockChoice_valid", "Query.rankedResults_arrange",
    "Query.rankedResults_eq_shown", "Query.rankedRun_arrange", "BlockCertificate.valid_bound",
    "Query.meaningOn_rankedRun", "Query.exists_certificate_of_meaningOn", "Query.sample_on",
    "Query.meaning_iff", "Query.sound", "Query.complete", "Query.sample", "sameCanon_iff",
    "Query.checkOn_iff", "Query.checkOn_sound", "Query.checkOn_complete",
    "Query.searchWithOn_found", "BlockCertificate.validIn_iff", "Query.check_iff",
    "Query.check_sound", "Query.check_complete", "Query.searchWith_found",
    "Query.listableOn_of_blockTest", "Query.listableOn_bound",
    "Query.blockStep_meaning_of_listable", "Query.mem_possibleResults_iff_blockStep",
    "Query.mem_possibleResults_iff_meaningOn", "Query.mem_possibleResults_iff_meaning",
    "Query.windowEmpty_literal", "Query.windowEmpty_bound", "Query.blockStep_meaning_of_limit_zero",
    "Query.possibleResults_of_limit_zero", "classesSingle_sameRecord_iff",
    "Query.distinctRecordsCertain_eq_test", "Query.listableOn_eq",
    "Query.exists_sorted_of_meaningOn", "Query.exists_sorted_perm_of_meaningOn",
    "Query.length_of_meaningOn", "Query.perm_of_meaningOn",
    "Query.exists_sorted_of_meaningOn_window", "Query.card_toBag_of_meaningOn",
    "Query.perm_of_meaningOn_plain", "Query.mem_meaningOn_plain", "Query.mem_meaningOn_ungrouped",
    "Query.arrange_meaningOn_ungrouped", "Query.overflowExits_of_sumFree",
    "Query.overflowOutcome_of_sumFree", "Query.listableOn_of_ungrouped",
    "Query.permittedOn_of_listableOn",
))
"""The audit checks these theorems of the bag module, the certificate module and the query steps
for forbidden axioms."""

COMPILE_DEADLINE_SECONDS = 60
"""The deadline for the audit file, which imports the root modules of the model and the finders."""

AXIOM_REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                          re.DOTALL)
"""One report of `#print axioms`: the theorem and its axioms, if it has any."""


def audit_source(names: Sequence[str]) -> str:
    """The Lean source that prints the axioms of each named theorem of the model. It imports the
    root of the model and the root of the finders, which the root of the model does not import."""
    imports = "import Belay.Sqlite.Model\nimport Belay.Sqlite.Model.Finders\n"
    return imports + "".join(f"#print axioms {name}\n" for name in names)


def axiom_problems(printed: str, names: Sequence[str]) -> list[str]:
    """Each named theorem that has no report in `printed`, then each report with an axiom outside
    `ALLOWED_AXIOMS`."""
    reports = {name: {part.strip() for part in axioms.split(",") if part.strip()}
               for name, axioms in AXIOM_REPORT.findall(printed)}
    missing = [f"{name}: no axiom report" for name in names if name not in reports]
    forbidden = [f"{name}: forbidden axioms {sorted(axioms - ALLOWED_AXIOMS)}"
                 for name, axioms in reports.items() if axioms - ALLOWED_AXIOMS]
    return missing + forbidden


@pytest.mark.unit
def test_audit_rejects_a_forbidden_axiom_and_a_missing_report() -> None:
    """`axiom_problems` names a theorem without a report and a theorem with `sorryAx`."""
    printed = ("'A.one' depends on axioms: [propext,\n sorryAx]\n"
               "'A.two' does not depend on any axioms\n")
    assert axiom_problems(printed, ("A.one", "A.two", "A.three")) == [
        "A.three: no axiom report", "A.one: forbidden axioms ['sorryAx']"]


@pytest.mark.unit
def test_audit_accepts_the_allowed_axioms() -> None:
    """`axiom_problems` accepts reports with the allowed axioms only, or with no axioms."""
    printed = ("'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
               "'A.two' does not depend on any axioms\n")
    assert axiom_problems(printed, ("A.one", "A.two")) == []


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
def test_bag_theorems_use_only_the_allowed_axioms(runtime_root: Path, lean_sysroot: Path,
                                                   tmp_path: Path) -> None:
    """Each theorem of `AUDITED_THEOREMS`, of the bag, certificate and query step modules, in the
    built model has a report with allowed axioms only.
    The audit imports only the model, so it needs the model's library and not the runtime's."""
    source = tmp_path / "BagAxioms.lean"
    source.write_text(audit_source(AUDITED_THEOREMS))
    library = runtime_root / "packages/belay-sqlite-model/.lake/build/lib/lean"
    require_file(library / "Belay/Sqlite/Model.olean")
    result = run_command([str(lean_sysroot / "bin/lean"), str(source)], cwd=tmp_path,
                         timeout=COMPILE_DEADLINE_SECONDS,
                         environment={**os.environ, "LEAN_PATH": str(library)})
    assert result.returncode == 0, result.diagnostic()
    assert axiom_problems(result.stdout, AUDITED_THEOREMS) == [], result.stdout
