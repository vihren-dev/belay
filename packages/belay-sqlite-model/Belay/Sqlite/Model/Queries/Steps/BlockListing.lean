import Belay.Sqlite.Model.Queries.Steps.BlockMeaning
import Belay.Sqlite.Model.Queries.Steps.WindowZero
import Belay.Sqlite.Model.Queries.Evaluation.ExceptCombineLaws
import Belay.Sqlite.Model.Bags.WindowMap

set_option doc.verso true

/-! A listable block enumerates exactly the canonical forms of its permitted rankings. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For every query and list of source rows, a literal zero limit permits exactly the empty
ranking. Proof sketch: each window is empty. The default groups, DISTINCT order and rank
supply an input to that window. -/
theorem Query.blockMeaning_of_limit_zero (context : EvalContext) {query : Query}
    (rows : GroupRows) (zero : query.limit = some 0) :
    query.blockMeaning context (Bag.ofList rows) = pure [] := by
  unfold Query.blockMeaning
  rw [Bag.filter_ofList, zero]
  refine ND.ext fun out => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, ranked, _, w, hw, rfl⟩
    rw [Ranked.window_zero] at hw
    cases hw
    rfl
  · rintro rfl
    let kept := filtered context query rows
    let found := records context query kept
    let unique := match query.distinct with
      | some cols => distinctRecords cols found
      | none => found
    refine ⟨Bag.ofList found, Query.recordsMeaning_of_valid kept (c := {}) (by simp),
      Bag.ofList unique, (distinctMeaning_iff ..).mpr ⟨none, by simp, ?_⟩,
      (Ranked.rankLists query.recordOrder unique).map Bag.ofList, ?_, [], ?_, rfl⟩
    · rfl
    · rw [Ranked.rank_ofList _ query.recordOrder_total query.recordOrder_trans]
      rfl
    · rw [Ranked.window_zero]
      rfl

/-- For a list with one record per DISTINCT representation, every input order gives the
default bag. Proof sketch: the checked comparison agrees with exact record equality on
these records, so the bag operation is deterministic. Its sample uses the list itself. -/
private theorem distinctMeaning_certain (collations : List Collation) (found : List Record)
    (certain : Certificates.classesSingle (sameRecord collations) found = true) :
    distinctMeaning (some collations) (Bag.ofList found) =
      pure (Bag.ofList (distinctRecords collations found)) := by
  have cmp := (Certificates.classesSingle_iff (same := sameRecord collations)
    (fun r => sameOutput_self collations r.1) found).mp certain
  obtain ⟨only, h⟩ := Bag.distinct_deterministic (sameRecord collations) (Bag.ofList found)
    (fun x hx y hy => ⟨cmp x hx y hy, fun e => e ▸ sameOutput_self collations x.1⟩)
  have sample : distinctMeaning (some collations) (Bag.ofList found)
      (Bag.ofList (distinctRecords collations found)) := ⟨found, rfl, rfl⟩
  change distinctMeaning (some collations) (Bag.ofList found) = pure only at h
  rw [h] at sample ⊢
  cases sample
  rfl

/-- The records that a block ranks with default group choices and DISTINCT representatives.
Use the block's own records here, including when a compound query contains this block. -/
def Query.defaultBlockRecords (context : EvalContext) (query : Query) (rows : GroupRows) :
    List Record :=
  let found := records context query (filtered context query rows)
  match query.distinct with
  | some cols => distinctRecords cols found
  | none => found

/-- If the record and DISTINCT checks both pass, the block permits exactly the visible
projection of the window over its default record groups. Proof sketch: each check fixes
the bag it tests. Ranking the default records then gives their ordered tie groups. -/
theorem Query.blockMeaning_of_certainRecords {context : EvalContext} {query : Query}
    {rows : GroupRows} (head : query.headCertain context rows = true)
    (distinct : query.distinctRecordsCertain context rows = true) :
    query.blockMeaning context (Bag.ofList rows) = Ranked.map Prod.fst <$>
      Ranked.window query.offset query.limit ((Ranked.rankLists query.recordOrder
        (query.defaultBlockRecords context rows)).map Bag.ofList) := by
  let kept := filtered context query rows
  let found := records context query kept
  have only : distinctMeaning query.distinct (Bag.ofList found) =
      pure (Bag.ofList (query.defaultBlockRecords context rows)) := by
    unfold Query.distinctRecordsCertain at distinct
    unfold Query.defaultBlockRecords
    cases hd : query.distinct with
    | none => rfl
    | some cols =>
      rw [hd] at distinct
      exact distinctMeaning_certain cols found distinct
  unfold Query.blockMeaning
  rw [Bag.filter_ofList]
  change (query.recordsMeaning context (Bag.ofList kept) >>= _) = _
  rw [Query.recordsMeaning_of_certain (kept := kept) head, pure_bind]
  change (distinctMeaning query.distinct (Bag.ofList found) >>= _) = _
  rw [only, pure_bind]
  rw [Ranked.rank_ofList _ query.recordOrder_total query.recordOrder_trans, pure_bind]

/-- For every noncompound query with a literal limit, if the block is listable on its source
rows, its permitted rankings are exactly the windows over the default visible tie groups.
Proof sketch: zero limits give the empty result. Otherwise the records and DISTINCT are
certain. Ranking gives the default tie groups and projection commutes with their window. -/
theorem Query.blockMeaning_of_listable {context : EvalContext} {query : Query} {rows : GroupRows}
    (simple : query.compound = none) (literal : query.limitParameter = none)
    (listable : query.listableOn context rows = true) :
    query.blockMeaning context (Bag.ofList rows) = Ranked.window query.offset query.limit
      ((query.tieGroupRows context rows).map Bag.ofList) := by
  rw [Query.listableOn, Bool.or_eq_true, Query.windowEmpty_literal context literal,
    beq_iff_eq] at listable
  rcases listable with zero | listable
  · rw [Query.blockMeaning_of_limit_zero context rows zero, zero, Ranked.window_zero]
  obtain ⟨head, distinct⟩ := Bool.and_eq_true_iff.mp listable
  rw [Query.blockMeaning_of_certainRecords head distinct, Ranked.window_map]
  simp only [Query.tieGroupRows, Ranked.map, List.map_map, Query.uniqueRecords, simple]
  rfl

/-- For each context, query, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the
values of the context, and source rows: {lit}`bound` is listable on the rows exactly when the
query is. Proof sketch: the windows of both keep no row together
({name}`Query.windowEmpty_bound`), and {lit}`bound` is the query with other window fields
({name}`Query.bindWindow_some`), which the other tests do not read. -/
theorem Query.listableOn_bound {context : EvalContext} {query bound : Query}
    (found : query.bindWindow context.parameters = some bound) (rows : List (List Value)) :
    bound.listableOn context rows = query.listableOn context rows := by
  have empty := Query.windowEmpty_bound found
  obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
  unfold Query.listableOn
  rw [empty]
  rfl

/-- The listing law over source rows (ADR 0035, D9): for each context, query that is not compound
and whose {lit}`LIMIT` is not a parameter, source rows on which the query is listable
({name}`Query.listableOn`), and ranked result {lit}`result`: {lit}`result` is in the list of the
results of the evaluator ({name}`Query.possibleResults`) exactly when the block relation
on the bag of the rows permits a result whose canonical form ({name}`Ranked.canon`) is
{lit}`result`. Proof sketch: the meaning is the window of the tie groups
({name}`Query.blockMeaning_of_listable`), and the list of the window results over these groups
permits exactly the results of that window ({name}`Ranked.mem_windowResults`). -/
theorem Query.mem_possibleResults_iff_blockMeaning {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (literal : query.limitParameter = none) (listable : query.listableOn context rows = true)
    (result : Ranked (List Value)) :
    result ∈ query.possibleResults context rows ↔
      ∃ permitted, query.blockMeaning context (Bag.ofList rows) permitted ∧
        permitted.canon = result := by
  rw [Query.blockMeaning_of_listable simple literal listable, Query.possibleResults,
    List.mem_map]
  simp only [Ranked.mem_windowResults]

/-- The listing law with the window bound (ADR 0035, D9): for each context, query that is not
compound, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the values of the
context, source rows on which the query is listable, and ranked result {lit}`result`:
{lit}`result` is in the list of the results of {lit}`bound` ({name}`Query.possibleResults`)
exactly when the meaning of the query on the bag of the rows ({name}`Query.meaningOn`) permits a
result whose canonical form is {lit}`result`.
Proof sketch: the meaning reads the block relation of {lit}`bound`, and {lit}`bound` is listable
({name}`Query.listableOn_bound`); then {name}`Query.mem_possibleResults_iff_blockMeaning`. -/
theorem Query.mem_possibleResults_iff_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (found : query.bindWindow context.parameters = some bound)
    (listable : query.listableOn context rows = true) (result : Ranked (List Value)) :
    result ∈ bound.possibleResults context rows ↔
      ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
        permitted.canon = result := by
  have literal : bound.limitParameter = none := by
    obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
    rfl
  rw [Query.mem_possibleResults_iff_blockMeaning (Query.bound_simple found simple) literal
    ((Query.listableOn_bound found rows).trans listable)]
  simp only [Query.meaningOn, found, Option.some.injEq, exists_eq_left']

end Belay.Sqlite.Model.Resolved
