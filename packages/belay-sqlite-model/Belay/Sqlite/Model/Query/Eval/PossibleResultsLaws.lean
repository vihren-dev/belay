module

public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Bags.RankLaws
import Belay.Sqlite.Model.Bags.WindowMappingLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws

public section

set_option doc.verso true

/-! The laws of the results that SQLite may give ({name}`Belay.Sqlite.Model.Resolved.Query.possibleResults`):
a list of rows is permitted by some result exactly when it is the window of {lit}`OFFSET` and
{lit}`LIMIT` over a permutation of the query's records that is in order by the {lit}`ORDER BY`
terms ({lit}`Query.exists_arrange_possibleResults_iff`). So the one result that the model
computes, {name}`Belay.Sqlite.Model.Resolved.Query.results`, is permitted, each result has as
many rows, and the list of results is never empty. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every query and records {lit}`a` and {lit}`b`: {lit}`a` comes before {lit}`b`, or
{lit}`b` before {lit}`a`, or both, by {name}`Query.recordOrder`. Proof sketch: the comparison of
the sort values is oriented ({name}`compareSort_transCmp`). -/
theorem Query.recordOrder_total (query : Query) (a b : Record) :
    (query.recordOrder a b || query.recordOrder b a) = true := by
  have := compareSort_transCmp (query.orderBy.map fun term => (term.descending, term.collation))
  unfold Query.recordOrder
  rw [Std.OrientedCmp.eq_swap (cmp := compareSort _) (a := b.2)]
  cases compareSort (query.orderBy.map fun term => (term.descending, term.collation)) a.2 b.2 <;> rfl

/-- For every query and records {lit}`a`, {lit}`b` and {lit}`c`: if {lit}`a` comes before
{lit}`b` and {lit}`b` before {lit}`c` by {name}`Query.recordOrder`, then {lit}`a` comes before
{lit}`c`. Proof sketch: the comparison of the sort values is transitive
({name}`compareSort_transCmp`). -/
theorem Query.recordOrder_trans (query : Query) (a b c : Record) :
    query.recordOrder a b = true → query.recordOrder b c = true → query.recordOrder a c = true := by
  have := compareSort_transCmp (query.orderBy.map fun term => (term.descending, term.collation))
  exact Std.TransCmp.isLE_trans

/-- For every window and function, the window over the images of a list is the images of the
window over the list. Proof sketch: a map commutes with a drop and a take. -/
theorem slice_map {α β : Type} (skip : Nat) (keep : Option Nat) (f : α → β) (items : List α) :
    Bags.slice skip keep (items.map f) = (Bags.slice skip keep items).map f := by
  cases keep <;> simp [Bags.slice_none, Bags.slice_some, List.map_drop, List.map_take]

/-- Results law: for every context, query, rows and list {lit}`L` of rows, some result that the
model permits for the query over the rows ({name}`Query.possibleResults`) permits {lit}`L`
({name}`Bags.Ranked.arrange`) if and only if there is a list {lit}`sorted` of records such that:
- {lit}`sorted` is a permutation of the query's records ({name}`Query.uniqueRecords`);
- each record of {lit}`sorted` comes before each later one by {name}`Query.recordOrder`;
- {lit}`L` is the result rows of the records that the window of {lit}`OFFSET` and {lit}`LIMIT`
  takes from {lit}`sorted` ({name}`Bags.slice`).

Without {lit}`ORDER BY`, every permutation of the records is in order. Proof sketch: a result is
the canonical form of a window over the tie groups ({name}`Bags.Ranked.mem_windowResults`), which
permits the same lists ({name}`Bags.Ranked.arrange_canon`); the lists of a window are the
windows over the lists of the groups ({name}`Bags.Ranked.window_arrange`), and the groups of the
records permit exactly their sorted permutations ({name}`Bags.Ranked.arrange_rankLists`). -/
theorem Query.exists_arrange_possibleResults_iff (context : EvalContext) (query : Query)
    (rows : List (List Value)) (L : List (List Value)) :
    (∃ result ∈ query.possibleResults context rows, result.arrange L) ↔
      ∃ sorted : List Record, sorted.Perm (query.uniqueRecords context rows) ∧
        sorted.Pairwise (fun a b => query.recordOrder a b = true) ∧
        L = (Bags.slice query.offset query.limit sorted).map Prod.fst := by
  have groups : (query.tieGroupRows context rows).map Bags.Bag.ofList =
      Bags.Ranked.map Prod.fst ((Bags.Ranked.rankLists query.recordOrder (query.uniqueRecords context rows)).map
        Bags.Bag.ofList) := by
    simp [Query.tieGroupRows, Bags.Ranked.map_groups, Function.comp_def]
  have windows := congrFun (Bags.Ranked.window_arrange query.offset query.limit
    ((query.tieGroupRows context rows).map Bags.Bag.ofList)) L
  have sortedLists (whole : List (List Value)) :
      Bags.Ranked.arrange ((query.tieGroupRows context rows).map Bags.Bag.ofList) whole ↔
        ∃ sorted : List Record, (sorted.Perm (query.uniqueRecords context rows) ∧
          sorted.Pairwise (fun a b => query.recordOrder a b = true)) ∧ whole = sorted.map Prod.fst := by
    rw [groups, Bags.Ranked.arrange_map, Bags.ND.map_apply]
    have ranked := Bags.Ranked.arrange_rankLists query.recordOrder query.recordOrder_total query.recordOrder_trans
      (query.uniqueRecords context rows)
    constructor
    · rintro ⟨sorted, arranged, rfl⟩
      exact ⟨sorted, (ranked sorted).mp arranged, rfl⟩
    · rintro ⟨sorted, ordered, rfl⟩
      exact ⟨sorted, (ranked sorted).mpr ordered, rfl⟩
  constructor
  · rintro ⟨result, member, arranged⟩
    obtain ⟨window, inWindows, rfl⟩ := List.mem_map.mp member
    rw [Bags.Ranked.arrange_canon] at arranged
    have permitted : (Bags.slice query.offset query.limit <$>
        Bags.Ranked.arrange ((query.tieGroupRows context rows).map Bags.Bag.ofList)) L :=
      windows ▸ ⟨window, (Bags.Ranked.mem_windowResults _ _ _ _).mp inWindows, arranged⟩
    obtain ⟨whole, wholeArranged, rfl⟩ := permitted
    obtain ⟨sorted, ⟨perm, pairwise⟩, rfl⟩ := (sortedLists whole).mp wholeArranged
    exact ⟨sorted, perm, pairwise, slice_map ..⟩
  · rintro ⟨sorted, perm, pairwise, rfl⟩
    have permitted : (Bags.slice query.offset query.limit <$>
        Bags.Ranked.arrange ((query.tieGroupRows context rows).map Bags.Bag.ofList))
          ((Bags.slice query.offset query.limit sorted).map Prod.fst) :=
      ⟨sorted.map Prod.fst, (sortedLists _).mpr ⟨sorted, ⟨perm, pairwise⟩, rfl⟩, (slice_map ..).symm⟩
    obtain ⟨window, windowed, arranged⟩ := windows ▸ permitted
    exact ⟨window.canon, List.mem_map.mpr ⟨window, (Bags.Ranked.mem_windowResults _ _ _ _).mpr windowed, rfl⟩,
      (Bags.Ranked.arrange_canon window).symm ▸ arranged⟩

/-- For every context, query, rows, result {lit}`result` that the model permits and list
{lit}`L` that the result permits: {lit}`L` is the result rows of the window of {lit}`OFFSET` and
{lit}`LIMIT` over a permutation of the query's records that is in order by
{name}`Query.recordOrder`. Proof sketch: one direction of
{name}`Query.exists_arrange_possibleResults_iff`. -/
theorem Query.exists_sorted_of_arrange {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} {L : List (List Value)} (member : result ∈ query.possibleResults context rows)
    (arranged : result.arrange L) :
    ∃ sorted : List Record, sorted.Perm (query.uniqueRecords context rows) ∧
      sorted.Pairwise (fun a b => query.recordOrder a b = true) ∧
      L = (Bags.slice query.offset query.limit sorted).map Prod.fst :=
  (Query.exists_arrange_possibleResults_iff context query rows L).mp ⟨result, member, arranged⟩

/-- For every context, query and rows, {name}`Query.results` is the result rows of the window of
{lit}`OFFSET` and {lit}`LIMIT` over the records in the stable order of
{name}`Query.recordOrder`. Proof sketch: unfold both, case by case on {lit}`LIMIT`. -/
theorem Query.results_slice (context : EvalContext) (query : Query) (rows : List (List Value)) :
    query.results context rows =
      (Bags.slice query.offset query.limit (Bags.stableSort query.recordOrder (query.uniqueRecords context rows))).map
        Prod.fst := by
  unfold Query.results Query.recordOrder
  cases query.limit <;> simp only [Bags.slice_none, Bags.slice_some] <;> rfl

/-- For every context, query and rows, some result that the model permits for the query
({name}`Query.possibleResults`) permits the one result that the model computes
({name}`Query.results`). Proof sketch: the stable sort of the records is a permutation of them
in order ({name}`sort_sorted`), so {name}`Query.exists_arrange_possibleResults_iff` applies to it. -/
theorem Query.exists_arrange_results (context : EvalContext) (query : Query) (rows : List (List Value)) :
    ∃ result ∈ query.possibleResults context rows, result.arrange (query.results context rows) :=
  (Query.exists_arrange_possibleResults_iff context query rows _).mpr
    ⟨_, Bags.stableSort_perm _ _, sort_sorted _ _, Query.results_slice context query rows⟩

/-- For every context, query and rows, SQLite may give at least one result
({name}`Query.possibleResults`). Proof sketch: a result permits {name}`Query.results`
({name}`Query.exists_arrange_results`). -/
theorem Query.possibleResults_ne_nil (context : EvalContext) (query : Query) (rows : List (List Value)) :
    query.possibleResults context rows ≠ [] := by
  obtain ⟨result, member, -⟩ := Query.exists_arrange_results context query rows
  exact List.ne_nil_of_mem member

/-- For every context, query, rows, result that the model permits and list {lit}`L` that the
result permits: {lit}`L` has as many rows as the one result of the model
({name}`Query.results`). Proof sketch: both are windows over permutations of the records
({name}`Query.exists_sorted_of_arrange`, {name}`Query.results_slice`), and a window over a list
has a length that depends only on the length of the list ({name}`Bags.length_slice`). -/
theorem Query.length_of_arrange {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} {L : List (List Value)} (member : result ∈ query.possibleResults context rows)
    (arranged : result.arrange L) : L.length = (query.results context rows).length := by
  obtain ⟨sorted, perm, -, rfl⟩ := Query.exists_sorted_of_arrange member arranged
  rw [Query.results_slice, List.length_map, List.length_map, Bags.length_slice, Bags.length_slice, perm.length_eq,
    (Bags.stableSort_perm _ _).length_eq]

/-- For every context, query, rows and result that the model permits: the bag of all the rows
of the result ({name}`Bags.Ranked.toBag`) has as many rows as the one result of the model
({name}`Query.results`). Proof sketch: the result permits some list
({name}`Bags.Ranked.arrange_nonempty`), which has the rows of the bag
({name}`Bags.Ranked.mem_toBag_of_arrange`) and the length of {name}`Query.results`
({name}`Query.length_of_arrange`). -/
theorem Query.card_toBag_of_mem_possibleResults {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} (member : result ∈ query.possibleResults context rows) :
    result.toBag.card = (query.results context rows).length := by
  obtain ⟨L, arranged⟩ := Bags.Ranked.arrange_nonempty result
  rw [(Bags.Ranked.mem_toBag_of_arrange arranged (L.headD [])).2, Query.length_of_arrange member arranged]

/-- For every context, query and rows, each result that the model permits is in canonical form:
it is its own canonical form ({name}`Bags.Ranked.canon`). Proof sketch: each result is the
canonical form of a window ({name}`Bags.Ranked.canon_canon`). -/
theorem Query.canon_of_mem_possibleResults {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} (member : result ∈ query.possibleResults context rows) :
    result.canon = result := by
  obtain ⟨window, -, rfl⟩ := List.mem_map.mp member
  exact Bags.Ranked.canon_canon window

/-!
# Laws of the run for the readers that refuse an uncertain DISTINCT

The settled run ({name}`Belay.Sqlite.Model.Resolved.Query.settledRun`) is the run when the
DISTINCT is settled, it keeps the overflow and the mismatch of the run, and for a query that is
not compound its fault depends on the certainty test of its reader. The definitions are in
{lit}`NestedQuery.lean`, which has no theorems, so a run reads them without these proofs.
-/

/-- For each context, query that is not compound, source rows, query {lit}`bound` that the
window binds to with the values of the context and choice {lit}`readsOrder`: the DISTINCT is
settled ({name}`Query.distinctSettled`) exactly when the test of the evaluator on {lit}`bound`
holds: {name}`Query.distinctRecordsCertain` with {lit}`readsOrder` (the default), else
{name}`Query.distinctRowsCertain`. Proof sketch: unfold {name}`Query.distinctSettled` and rewrite
with the two premises; the test of {lit}`bound` stays. -/
theorem Query.distinctSettled_single {context : EvalContext} {query bound : Query}
    (rows : List (List Value)) (single : query.compound = none)
    (window : query.bindWindow context.parameters = some bound) (readsOrder : Bool := true) :
    query.distinctSettled context rows readsOrder =
      if readsOrder then bound.distinctRecordsCertain context rows
      else bound.distinctRowsCertain context rows := by
  simp [Query.distinctSettled, single, window]

/-- For each context, query, source rows, choice {lit}`readsOrder` and certificate: when the
DISTINCT is settled for the choice ({name}`Query.distinctSettled`), the settled run with the
choice is the run ({name}`Query.run`). Proof sketch: a settled DISTINCT makes
{name}`Query.refusesDistinct` false, so {name}`Query.settledRun` keeps the run. -/
theorem Query.settledRun_of_settled {context : EvalContext} {query : Query}
    {rows : List (List Value)} {readsOrder : Bool}
    (settled : query.distinctSettled context rows readsOrder = true)
    (certificate : BlockCertificate := {}) :
    query.settledRun context rows certificate readsOrder = query.run context rows certificate := by
  simp [Query.settledRun, Query.refusesDistinct, settled]

/-- For each context, query that is not compound, source rows, certificate, query {lit}`bound`
that the window binds to with the values of the context and choice {lit}`readsOrder`: the settled
run is the result rows of {lit}`bound`; the fault {lean}`Fault.must` when {lit}`bound` certainly
fails ({name}`Query.mustFail`), else {lean}`Fault.may` when it possibly fails
({name}`Query.mayFail`) or its DISTINCT is uncertain ({name}`Query.distinctRecordsCertain` with
{lit}`readsOrder`, the default, else {name}`Query.distinctRowsCertain`), else {lean}`Fault.none`;
the overflow of {name}`Query.fails`; and no mismatch. Proof sketch:
rewrite the run with {lit}`bound` ({name}`Query.distinctSettled`), then split on the certain
failure, the possible failure and the DISTINCT test. -/
theorem Query.settledRun_single (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate := {}) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound)
    (readsOrder : Bool := true) :
    query.settledRun context rows certificate readsOrder =
      { rows := bound.results context rows certificate,
        fault := if bound.mustFail context rows then .must
          else if bound.mayFail context rows || !(if readsOrder then
            bound.distinctRecordsCertain context rows else bound.distinctRowsCertain context rows)
          then .may
          else .none,
        overflow := bound.fails context rows certificate, mismatch := false } := by
  simp only [Query.settledRun, Query.refusesDistinct, Query.run, Query.distinctSettled, single,
    window]
  cases readsOrder <;> cases bound.mustFail context rows <;> cases bound.mayFail context rows <;>
    cases bound.distinctRecordsCertain context rows <;>
    cases bound.distinctRowsCertain context rows <;> simp

/-- Compound queries handle duplicates in the compound operator. Proof sketch: select
the compound branch of the distinct check. -/
theorem Query.distinctSettled_compound {q : Query} {compound : Compound}
    (shape : q.compound = some compound) (context : EvalContext) (rows : List (List Value)) (reads : Bool) :
    q.distinctSettled context rows reads = true := by simp [Query.distinctSettled, shape]

/-- An invalid window needs no duplicate decision. Proof sketch: select the failed window branch. -/
theorem Query.distinctSettled_invalid_window {q : Query} {context : EvalContext}
    (single : q.compound = none) (window : q.bindWindow context.parameters = none)
    (rows : List (List Value)) (reads : Bool) : q.distinctSettled context rows reads = true := by
  simp [Query.distinctSettled, single, window]

end Belay.Sqlite.Model.Resolved
