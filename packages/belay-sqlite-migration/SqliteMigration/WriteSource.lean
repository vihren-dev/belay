import Belay.Sqlite.Model.Query.Eval.Production
import BelaySqlite.WriteSource

set_option doc.verso true

/-! Preserve every attempt at an insertion source, including its position
among alternatives. Equality here is stronger than equality of the sets
of orders because replay observes the index of the selected order. -/

namespace SqliteMigration.WriteSource
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved
open BelaySqlite.Write

/-- Sorting each bag preserves the order of its first appearances.
Proof sketch: the accumulated samples answer the same membership tests
as the accumulated bags because equal samples identify equal bags. -/
private theorem samples (xs : List (Bags.Bag (List Value))) :
    xs.eraseDups.map (Bags.Bag.sample rowOrder) =
      (xs.map (Bags.Bag.sample rowOrder)).eraseDups := by
  let f := Bags.Bag.sample rowOrder
  suffices ∀ acc,
      (List.eraseDupsBy.loop (· == ·) xs acc).map f =
      List.eraseDupsBy.loop (· == ·) (xs.map f) (acc.map f) from this []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro acc
    have same : (acc.map f).any (f x == ·) = acc.any (x == ·) := by
      apply Bool.eq_iff_iff.mpr
      simp [f, Bags.Bag.sample_eq_iff]
    simp only [List.map_cons, List.eraseDupsBy.loop, same]
    split <;> exact ih _

/-- Under every width, the ordered samples of the reference subbags
are the same lists as the retained ties in the replacement.
Proof sketch: take samples before deduplication using {name}`samples`. -/
private theorem selected (width : Nat) (rows : GroupRows) :
    (Bags.Bag.subBagsOf width rows).map (Bags.Bag.sample rowOrder) = takeTie width rows := by
  rw [Bags.Bag.subBagsOf, samples, List.map_map]
  rfl

/-- Sampling the reference ranking of every page gives exactly the
replacement's sorted ties, in the same order. Proof sketch: recurse over
input ties. Whole skips change the offset. A retained tie uses {name}`selected`
and its survivors determine the remaining limit. -/
private theorem sliced (skip : Nat) (keep : Option Nat) (gs : List GroupRows) :
    (Bags.Ranked.windowResults skip keep gs).map (List.map (Bags.Bag.sample rowOrder)) =
      windows skip keep gs := by
  induction gs generalizing skip keep with
  | nil => rfl
  | cons g gs ih =>
    rw [Bags.Ranked.windowResults.eq_def, windows.eq_def]
    dsimp only
    split
    · exact ih _ _
    cases keep with
    | none =>
      rw [← selected]
      simp only [List.map_map, Function.comp_def, List.map_cons]
      rfl
    | some n =>
      cases n with
      | zero => rfl
      | succ n =>
        dsimp only
        rw [← selected, ← ih]
        simp only [List.map_flatMap, List.flatMap_map, List.map_map,
          Function.comp_def, List.map_cons]

/-- Every sample splits into singleton rows precisely where the reference
canonicalization does. Proof sketch: represent a bag by its own sample,
then inspect the equal-row test on that list. -/
private theorem expand (b : Bags.Bag (List Value)) :
    List.map (Bags.Bag.sample rowOrder) (Bags.Ranked.canonGroup b) =
      expandTie (b.sample rowOrder) := by
  rw [← Bags.Bag.ofList_sample rowOrder b]
  change List.map _ (Bags.Ranked.canonGroupOfList (b.sample rowOrder)) = _
  rw [Bags.Bag.ofList_sample]
  unfold Bags.Ranked.canonGroupOfList Bags.Ranked.allEqual expandTie
  simp only [List.all_eq_true, beq_iff_eq]
  split
  · rw [List.map_map]
    rfl
  · simp only [List.map_cons, List.map_nil, Bags.Bag.ofList_sample]

/-- For every context, query and input, the list of visible orders agrees
with the reference, including the first sample and the order of replay.
Proof sketch: apply {name}`sliced` to the page and {name}`expand` to each
tie in the retained groups before arranging the rows. -/
theorem visible (ctx : EvalContext) (q : Query) (rows : GroupRows) :
    orders ctx q rows = q.visibleOrders ctx rows := by
  simp only [orders, Query.visibleOrders, Query.possibleResults, ← sliced,
    Bags.Ranked.canon, List.flatMap_map, List.map_flatMap, expand]
  rw [show rowBagDecEq = fun a b => a.instDecidableEq b from Subsingleton.elim _ _]

/-- Every context, query, database and consumption mode gives exactly
the reference production attempts, including gaps and partial rows before
failure. Proof sketch: share the order budget and source policy, then
substitute {name}`visible` in the continuation for a settled page. -/
theorem attempts (ctx : EvalContext) (q : Query) (db : Database) (streaming : Bool) :
    BelaySqlite.Write.attempts ctx q db streaming = q.productionAttempts ctx db streaming := by
  simp only [BelaySqlite.Write.attempts, Query.productionAttempts,
    Query.windowProductions, Query.preferredOrders, visible]

end SqliteMigration.WriteSource
