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
    "Bag.exists_perm_of_perm_map", "Bag.arrange_map", "Bag.ofList_eq_iff",
    "Bag.take_iff", "Bag.card_take", "Bag.take_of_card_le", "Bag.take_take",
    "Bag.filter_take_not_comm", "Bag.aggregate_of_perm", "Bag.take_bind_arrange",
    "Bag.distinct_deterministic", "Bag.distinct_beq_deterministic", "Bag.distinct_ofList_iff",
    "Bag.ofList_sample", "Bag.sample_eq_iff", "stableSort_perm", "stableSort_sorted",
    "SortOrder.stableSort_eq_of_perm",
    "Ranked.arrange_append", "Ranked.arrange_toBag", "Ranked.arrange_map",
    "Ranked.tieGroups_append", "Ranked.tieGroups_sorted_cons", "Ranked.tieGroups_bags_eq_of_perm",
    "Ranked.rank_deterministic", "Ranked.toBag_rank", "Ranked.rank_arrange_of_all_tie",
    "Ranked.observe_rank_trivial", "Ranked.window_arrange", "Ranked.card_window",
    "Ranked.card_window_sqlite", "Ranked.card_window_sqlite_ofBag", "Ranked.window_ofBag_iff",
    "Ranked.window_sqlite_ofBag_iff", "Ranked.arrange_canon", "Ranked.canon_canonical",
    "Ranked.eq_of_arrange_eq_of_canonical", "Ranked.arrange_eq_iff_canon",
    "Ranked.arrange_replicate_singletons", "Ranked.arrange_equal_rows",
    "equivalent_equivalence", "equivalent_unordered", "equivalent_pure_iff",
    "equivalent_but_canonical_results_differ",
    "Ranked.rank_ofList", "Bag.mem_sublistsOfLength", "Bag.mem_subBagsOf",
    "Ranked.mem_windowResults", "Ranked.mem_windowResults_sqlite", "Bag.mem_distinctResults",
    "Ranked.arrange_map_ofList", "Ranked.mem_toBag_of_arrange", "Ranked.arrange_rankLists",
    "Ranked.permits_iff", "mem_permutationsOf", "Bag.forall_arrange_ofList_iff",
    "Ranked.forall_arrange_cons_iff",
    "Bag.flatMap_ofList_ofList", "Bag.product_eq_flatMap", "Bag.mapM_apply", "Bag.traverse_ofList",
    "Bag.traverse_sample", "Bag.pick_map_perm", "Bag.filter_same_eq", "Bag.mem_groupBy",
    "Bag.card_pos_of_mem_groupBy", "Bag.groupBy_eq_of_partition", "ND.certain_iff",
    "ND.certain_bind", "ND.bind_mono", "Bag.map_arrange_sample", "Ranked.window_sample",
    "Bag.mem_filterMap", "Bag.card_filterMap_le", "Bag.filterMap_some", "Bag.filterMap_guard",
    "Bag.filterMap_filterMap", "Bag.map_filterMap", "Bag.filterMap_map", "Bag.filterMap_filter",
    "Bag.filter_filterMap", "Bag.filterMap_append", "Bag.take_iff_slice",
    "Ranked.flatten_windowLists", "Ranked.exists_lists", "Ranked.window_iff",
    "Ranked.tieGroups_sorted_apart", "Ranked.rankLists_apart", "Ranked.rankLists_perm",
    "Ranked.arrangeGroups_ofList", "Ranked.arrangeGroups_self", "Ranked.arrangeGroups_filter",
    "exists_perm_map_eq", "Ranked.exists_lists_map", "Ranked.windowLists_map", "Ranked.window_map",
    "Ranked.exists_sorted_of_arrange_windowLists",
)) + tuple(f"Belay.Sqlite.Model.Certificates.{name}" for name in (
    "Step.lawful_det", "Step.lawful_chain", "Step.lawful_each", "Step.lawful_pair",
    "Step.lawful_all", "Step.lawful_keepInput", "Step.lawful_readBlock", "Step.once_meaning",
    "Step.lawful_once", "CertaintyTest.meaning_eq_sample", "Step.checkWith_sound",
    "Step.checkWith_complete", "search_found", "search_exhausted", "search_stopped",
    "Step.searchWith_found", "Finder.search_found",
    "Step.lawful_arrange", "Step.validEach_arrange_iff", "Step.eq_of_perm_of_allEqual",
    "Step.lawful_window", "Step.window_sample_flatten", "Step.lawful_transport_iff",
    "Step.lawful_transport", "Step.lawful_through_iff", "Step.lawful_through", "Step.lawful_mapOut",
    "CertaintyTest.arrange", "CertaintyTest.chain", "CertaintyTest.each", "CertaintyTest.pair",
    "CertaintyTest.all", "CertaintyTest.once", "CertaintyTest.transport", "CertaintyTest.through",
    "CertaintyTest.mapOut", "Step.lawful_of_sameResults", "CertaintyTest.ofSameResults",
    "Step.all_shown_stepWith", "Step.validAll_map_iff", "Step.validEach_map", "Step.lawful_allMap",
    "CertaintyTest.allMap",
    "Step.lawful_distinct", "Step.lawful_distinctOr", "Step.windowLists_same",
    "Step.rankWindowInto_self", "Step.lawful_rankWindow", "Step.lawful_orderTail",
    "Step.orderTail_flatten", "CertaintyTest.rankWindow_test", "CertaintyTest.orderTail_test",
    "Step.validEach_iff", "Step.rankWindow_meaning", "Step.orderTail_meaning_of_test",
    "Step.classesSingle_iff",
)) + tuple(f"Belay.Sqlite.Model.{name}" for name in (
    "RangeExit.describes_unique", "rangeExit_describes", "rangeExit_eq_iff",
    "sumOrderTest_eq_none", "sumOrderTest_describes", "sumOrderTest_eq_some_iff",
    "Resolved.Aggregate.sum_fails_describes",
)) + tuple(f"Belay.Sqlite.Model.Resolved.{name}" for name in (
    "ofList_sourceRows", "join_toBag", "foldlM_join_toBag", "Query.source_toBag",
    "ofList_joinMatches", "ofList_joinRow", "ofList_unmatchedRight", "ofList_joinRows",
    "joinRows_perm", "joinStep_lawful", "fromStep_lawful", "whereStep_lawful",
    "inExtremumClass_iff", "inExtremumClass_perm", "extremum_inExtremumClass",
    "extremumStep_lawful", "eq_extremum_of_certain", "CertaintyTest.extremumStep",
    "inExtremumClass_iff_compare", "extremum_perm_inExtremumClass",
    "orderFreeStep_lawful", "arrangedStep_lawful", "CertaintyTest.arrangedBy",
    "minStep_lawful", "maxStep_lawful", "maxStep_sample", "minStep_valid_arranged",
    "maxStep_valid_arranged", "CallChoice.arrange_perm", "sameResults_arranged",
    "sameResults_orderFree", "memberCheck_iff", "extremumMember_max", "sameResults_extremum",
    "sameResults_min", "sameResults_max", "callStep_lawful", "callStep_sample", "callTest",
    "callStep_meaning_of_test", "readerStep_lawful", "fixedStep_lawful", "lookup_keyedEntries",
    "groupBlock_lawful", "composedGroupStep_lawful", "composedGroupTest",
    "composedGroupStep_run_stepChoice", "stepChoice_valid", "ofStepChoice_valid",
    "groupRecordStep_sameResults", "groupRecordStep_lawful", "groupRecordTest",
    "groupRecordStep_sample", "groupingStep_lawful", "recordsStep_lawful", "recordsTest",
    "recordsStep_run", "BlockCertificate.group_valid", "recordsChoice_valid",
    "recordsStep_permits", "recordsStep_sample",
    "Query.blockStep_lawful", "Query.blockStep_run", "Query.blockStep_valid_iff",
    "BlockCertificate.blockChoice_valid", "Query.blockTest", "Query.blockTest_meaning",
    "nodup_of_groupsApart", "queryGroups_nodup", "lookup_zip_of_nodup", "records_ofRecordsChoice",
    "BlockCertificate.ofRecordsChoice_valid", "BlockCertificate.ofBlockChoice_valid",
    "Query.rankedResults_arrange", "Query.rankedResults_eq_shown", "Query.rankedRun_arrange",
    "BlockCertificate.valid_bound", "Query.meaningOn_rankedRun",
    "Query.exists_certificate_of_meaningOn", "Query.sample_on", "Query.meaning_iff",
    "Query.sound", "Query.complete", "Query.sample",
    "sameCanon_iff", "Query.checkOn_iff", "Query.checkOn_sound", "Query.checkOn_complete",
    "Query.searchWithOn_found", "BlockCertificate.validIn_iff", "Query.check_iff",
    "Query.check_sound", "Query.check_complete", "Query.searchWith_found",
    "Query.listableOn_of_blockTest",
    "Query.listableOn_bound", "Query.blockStep_meaning_of_listable",
    "Query.mem_possibleResults_iff_blockStep", "Query.mem_possibleResults_iff_meaningOn",
    "Query.mem_possibleResults_iff_meaning", "classesSingle_sameRecord_iff",
    "Query.distinctRecordsCertain_eq_test", "Query.listableOn_eq",
    "Query.distinctRecordsCertain_of_listableOn",
    "Query.exists_sorted_of_meaningOn",
    "Query.exists_sorted_perm_of_meaningOn", "Query.length_of_meaningOn",
    "Query.perm_of_meaningOn", "Query.exists_sorted_of_meaningOn_window",
    "Query.card_toBag_of_meaningOn", "Query.perm_of_meaningOn_plain", "Query.mem_meaningOn_plain",
    "Query.mem_meaningOn_ungrouped", "Query.arrange_meaningOn_ungrouped",
))
"""The main theorems of the bag module: the laws of the bag operations, of ORDER BY, LIMIT, OFFSET
and DISTINCT, of the canonical form, of equivalence and of the sample, the laws that connect
each enumeration of choices with its meaning, the law of the decision of permitted lists, and the
laws of the decision of a property of every permitted list, and the laws of joins, groups, one
choice for each row, certain results and the samples of the choice steps, the laws of a map that
drops rows, of the window over arranged tie groups and of a map of the rows after the window.
Then the main theorems of the certificate module, with the meaning of the tail of a block on a
certain DISTINCT: the law of each combinator of steps, of the certainty test, of the check with a
certificate and of the bounded search, the laws of the arrangement and the window steps, of a
step with another type of choice, of a step on a part of an input and of a map of its output, and
the certainty tests of the composed steps, whose definitions hold their laws. Then the laws of
the query steps: the exact test for the overflow of SUM over each order, the source, join and
WHERE steps over bags, the aggregate steps with their certainty tests, the step of a group with
its certificate, the step from the kept rows to the records, and the step of one query block
with its agreement with the evaluator and the theorems Sound, Complete and Sample, the laws
of the Level 1 check of a block over source rows and over a database and of its bounded search,
and the listing law of a listable block with its certain DISTINCT, and the laws of the order,
window, projection and aggregate rules of a result that the meaning of a block permits."""

COMPILE_DEADLINE_SECONDS = 60
"""The deadline for the audit file, which imports the model's root module."""

AXIOM_REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                          re.DOTALL)
"""One report of `#print axioms`: the theorem and its axioms, if it has any."""


def audit_source(names: Sequence[str]) -> str:
    """The Lean source that prints the axioms of each named theorem of the model."""
    return "import Belay.Sqlite.Model\n" + "".join(f"#print axioms {name}\n" for name in names)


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
