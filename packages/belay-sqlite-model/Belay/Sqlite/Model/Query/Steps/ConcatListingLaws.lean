module

import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.GroupsPairwiseLaws
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings

public section

set_option doc.verso true

/-! Listing the inputs to a single concatenation aggregate. -/

namespace Belay.Sqlite.Model.Resolved
open Bags
/-- If a group projects one aggregate with no shared calls, sort keys or HAVING clause,
its record contains precisely the chosen aggregate value. Expand the independent readers. -/
private theorem group_one {q : Query} (ctx : EvalContext) (rows : Bag (List Value))
    (call : Aggregate) (cols : q.columns = [.aggregate call]) (calls : q.groupCalls = [])
    (having : q.having = none) (sort : q.orderBy = []) :
    q.groupMeaning ctx rows = (fun v => some ([v], [])) <$> callMeaning ctx call rows := by
  apply ND.ext
  intro r
  simp [Query.groupMeaning, calls, cols, sort, having,
    columnMeaning, havingMeaning, ND.map_apply, ND.pure_apply, ND.bind_apply]
  constructor
  · rintro ⟨⟨⟨out, keys⟩, keep⟩, ⟨⟨⟨v, h, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨v, h, by simp [Query.readersOutcome, Query.sortValues, sort]⟩
  · rintro ⟨v, h, rfl⟩
    exact ⟨(([v], []), true), ⟨⟨⟨v,h,rfl⟩,rfl⟩,rfl⟩,
      by change some _ = q.readersOutcome _; simp [Query.readersOutcome, Query.sortValues, sort]⟩
/-- An ungrouped aggregate with one such column, no DISTINCT and an uncut window
permits exactly one singleton ranking for each value of the call on the filtered bag.
The group traversal yields one record. Its tie group and its window keep that record. -/
private theorem block_one {q : Query} (ctx : EvalContext) (rows : List (List Value))
    (call : Aggregate) (cols : q.columns = [.aggregate call]) (calls : q.groupCalls = [])
    (having : q.having = none) (sort : q.orderBy = []) (agg : q.aggregate = true)
    (ungrouped : q.groupBy = []) (distinct_ : q.distinct = none)
    (offset : q.offset = 0) (limit : q.limit = none) :
    q.blockMeaning ctx (Bag.ofList rows) =
      (fun v => [Bag.ofList [[v]]]) <$>
        callMeaning ctx call (Bag.ofList (filtered ctx q rows)) := by
  unfold Query.blockMeaning Query.recordsMeaning
  simp only [Bag.filter_ofList, agg, ↓reduceIte, groupsMeaning, ungrouped, List.isEmpty_nil,
    pure_bind, Bag.traverse_ofList, List.mapM_cons, List.mapM_nil,
    group_one ctx _ call cols calls
      having sort, distinctMeaning, distinct_, offset, limit]
  apply ND.ext
  intro r
  simp only [ND.map_apply, ND.bind_apply, ND.pure_apply]
  have win (x : Record) : Ranked.window 0 none [Bag.ofList [x]] = pure [Bag.ofList [x]] :=
    Ranked.window_singleton x
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨v,h,rfl⟩, rfl⟩, rfl⟩, rfl⟩, rank, hr, w, hw, rfl⟩
    rw [Bag.filterMap_ofList, Ranked.rank_ofList _ q.recordOrder_total q.recordOrder_trans] at hr
    cases hr
    simp only [List.filterMap_cons, id_eq, List.filterMap_nil, Ranked.rankLists_singleton, List.map_cons, List.map_nil] at hw
    rw [win] at hw
    cases hw
    simp only [Ranked.map_groups, List.map_cons, List.map_nil, Bag.map_ofList]
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    refine ⟨_, ⟨_, ⟨_, ⟨_, ⟨v,h,rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      [Bag.ofList [([v], [])]], ?_, [Bag.ofList [([v], [])]], ?_, by simp [Ranked.map_groups]⟩
    · rw [Bag.filterMap_ofList, Ranked.rank_ofList _ q.recordOrder_total q.recordOrder_trans]
      simp [Ranked.rankLists_singleton]
    · rw [win]
      rfl

/-- If {name}`Query.concatInputs` returns a listing, all the following hold.

* The query has no compound.
* {name}`Query.skipsDerived` is false in the supplied context.
* The join from the supplied cells succeeds. For every row list, the listing contains it
  exactly when it arranges a ranking permitted by the block on those joined rows.

The uncut aggregate yields one cell. Its concatenation can use every permutation
of the filtered rows. -/
theorem Query.concatInputs_iff (q : Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (cells : List Value) (fuel resultCost : Nat)
    {inputs : List (List (List Value))}
    (listed : q.concatInputs ctx db initial cells fuel resultCost = some inputs) :
    q.compound = none ∧ q.skipsDerived ctx = false ∧ ∃ src,
      q.joinOccurrences ctx db initial q.sources [] ⟨[cells],cells.length,.none,cells⟩ =
        some (.ok src) ∧ ∀ rows, rows ∈ inputs ↔ ∃ rank,
        q.meaningOn ctx (Bag.ofList src.rows) rank ∧ rank.arrange rows := by
  unfold concatInputs at listed
  split at listed <;> try contradiction
  rename_i e sep cols
  obtain ⟨_, shape, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨bound, hb, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨_, win, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨⟨n,width⟩, size, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨_, _, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨j, hj, listed⟩ := Option.bind_eq_some_iff.mp listed
  cases j with
  | error => contradiction
  | ok src =>
    cases listed
    simp [guard, failure, Bool.and_eq_true] at shape win
    obtain ⟨simple, agg, group, having, sort, calls, dist⟩ := shape
    obtain ⟨offset, limit⟩ := win
    refine ⟨simple, by simp [skipsDerived, hb, limit], src, hj, ?_⟩
    intro rows
    have body := block_one (q := bound) ctx src.rows (.groupConcat e sep)
    obtain ⟨l,o,rfl⟩ := Query.bindWindow_some _ q bound hb
    have formula := body cols (by simp [Query.groupCalls, calls]) having sort agg group dist
      offset limit
    simp only [Query.meaningOn, hb, Option.some.injEq, exists_eq_left', formula,
      callMeaning, Bag.aggregate_iff, ND.map_apply, Bag.arrange_ofList_iff, List.mem_eraseDups,
      List.mem_map, mem_permutationsOf]
    constructor
    · rintro ⟨order, perm, rfl⟩
      exact ⟨_, ⟨_, ⟨order,perm,rfl⟩, rfl⟩, Ranked.arrange_map_ofList [[[_]]]⟩
    · rintro ⟨_, ⟨_, ⟨order,perm,rfl⟩, rfl⟩, arranged⟩
      refine ⟨order, perm, ?_⟩
      rw [Ranked.arrange_singleton, Bag.arrange_ofList_iff, List.perm_singleton] at arranged
      exact arranged.symm

end Belay.Sqlite.Model.Resolved
