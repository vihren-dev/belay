module

import Belay.Sqlite.Model.Bags.DistinctLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.GroupsPairwiseLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
import all Belay.Sqlite.Model.Query.Steps.GroupPartitionLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws

public section

set_option doc.verso true

/-! Finite read sets preserve selected groups and block rankings. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

variable {ι κ α β : Type} {R : κ → ι → Prop}

/-- The grouping relation on a fixed bag requires finitely many comparisons when
each pair comparison has a finite demand. Preserve the fold that selects class heads
and the filter of each selected head. -/
theorem FiniteDemand.groupBy (b : Bag α) (f : α → α → Bool) (g : ι → α → α → Bool)
    (ef : Equivalence fun x y => f x y = true)
    (eg : ∀ i, Equivalence fun x y => g i x y = true)
    (pair : ∀ x y, FiniteDemand R fun i => f x y = g i x y) :
    FiniteDemand R fun i => b.groupBy f ef = b.groupBy (g i) (eg i) := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  let retain (same : α → α → Bool) (acc : List α) (x : α) :=
    if acc.any (same · x) then acc else acc ++ [x]
  have step (acc : List α) (x : α) : FiniteDemand R fun i =>
      retain f acc x = retain (g i) acc x := by
    apply (all acc (fun y _ => pair y x)).imp
    intro i h
    have hits : acc.any (f · x) = acc.any (g i · x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨y, hy, hit⟩ <;> exact ⟨y, hy, by simpa [← h y hy] using hit⟩
    simp only [retain, hits]
  have heads := fold step xs []
  let hs := Bag.firstOfEach f xs
  have members (x : α) := all xs (fun y _ => pair x y)
  apply (heads.both (all hs fun x _ => members x)).imp
  intro i h
  simp only [Bag.groupBy_ofList]
  have headsEq : hs = Bag.firstOfEach (g i) xs := by
    simpa only [hs, Bag.firstOfEach_eq, retain] using h.1
  rw [← headsEq]
  apply congrArg Bag.ofList
  apply List.map_congr_left
  intro x hx
  exact congrArg Bag.ofList (List.filter_congr (h.2 x hx))

variable {a : EvalContext} {other : ι → EvalContext}
variable (keep : ∀ row, FiniteDemand R fun i => a.AgreesAt (other i) row)

include keep in
/-- If agreement on each row has finite demand, a ranking permitted by the first
block meaning remains permitted under agreement on finitely many reads. For an aggregate, keep
each grouping comparison and the reads of the selected groups.
DISTINCT, sorting and the window read the resulting records. -/
theorem Query.demand_blockMeaning (q : Query) (b : Bag (List Value)) {rank}
    (sel : q.blockMeaning a b rank) :
    FiniteDemand R fun i => q.blockMeaning (other i) b rank := by
  let filtered := b.filter (wherePasses a q)
  have wf : FiniteDemand R fun i => filtered = b.filter (wherePasses (other i) q) := by
    apply (FiniteDemand.bag b fun row _ => keep row).imp
    intro i h
    apply Bag.filter_congr_mem
    intro x hx
    cases hf : q.filter <;> simp [wherePasses, hf, ((h x hx).eval _).1]
  obtain ⟨found, records, tail⟩ := sel
  change q.recordsMeaning a filtered found at records
  have replay : FiniteDemand R fun i => q.recordsMeaning (other i) filtered found := by
    unfold recordsMeaning at records ⊢
    split at records
    · rename_i agg
      obtain ⟨groups, selected, parts, built, rfl⟩ := records
      have stable : FiniteDemand R fun i => groupsMeaning (other i) q filtered groups := by
        unfold groupsMeaning at selected ⊢
        split at selected
        · exact FiniteDemand.always fun _ => by simpa [*] using selected
        · rename_i grouped
          have pair (x y : List Value) := ((keep x).both (keep y)).imp fun i h =>
            (show sameGroup a q.groupBy x y = sameGroup (other i) q.groupBy x y by
              simp only [sameGroup, fun e => (h.1.eval e).1, fun e => (h.2.eval e).1])
          have eq := FiniteDemand.groupBy filtered _ _ (sameGroup_equivalence a q.groupBy)
            (fun i => sameGroup_equivalence (other i) q.groupBy) pair
          exact eq.imp fun i hi => by simpa [grouped, ← hi] using selected
      have parts := FiniteDemand.traverse groups
        (g := fun i group => q.groupMeaning (other i) group)
        (fun group _ out ok => ((keep []).both (FiniteDemand.bag group fun r _ => keep r)).imp
          fun i h => (q.groupMeaning_congr group h.2 h.1 ▸ ok)) built
      exact (stable.both parts).imp fun i h => by
        simp only [agg, ↓reduceIte]
        exact ⟨_, h.1, _, h.2, rfl⟩
    · rename_i agg
      apply (FiniteDemand.bag filtered fun r _ => keep r).imp
      intro i h
      simp only [agg]
      change found = filtered.map _ at records ⊢
      rw [records]
      apply Bag.map_congr_mem
      intro r hr
      have here := h r hr
      have calls (call : Aggregate) : call.eval a [r] = call.eval (other i) [r] :=
        call.eval_agrees _ _ (by simpa using here)
      simp only [rowRecord, calls, fun e => (here.eval e).1]
  exact (wf.both replay).imp fun i h => ⟨found, h.1 ▸ h.2, tail⟩

end Belay.Sqlite.Model.Resolved
