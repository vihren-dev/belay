module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLinkLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootSoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableHeightLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck

public section

set_option doc.verso true

/-! Building a table for the next level of reads. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- If each requested key has a suitable witness, a finite list of suitable witnesses
covers the keys without duplicates. Add a witness only when the tail lacks its key. -/
theorem witnesses_for_keys {α β : Type} [DecidableEq α] (keys : List α)
    (key : β → α) (P : β → Prop) (has : ∀ k ∈ keys, ∃ e, key e = k ∧ P e) :
    ∃ es : List β, (es.map key).Nodup ∧ (∀ e ∈ es, P e) ∧ ∀ k ∈ keys, k ∈ es.map key := by
  induction keys with
  | nil => exact ⟨[], by simp⟩
  | cons k ks ih =>
    obtain ⟨es, distinct, good, covered⟩ := ih fun i hi => has i (List.mem_cons_of_mem _ hi)
    by_cases hit : k ∈ es.map key
    · exact ⟨es, distinct, good, by simpa only [List.forall_mem_cons] using And.intro hit covered⟩
    · obtain ⟨e, he, ok⟩ := has k (by simp)
      refine ⟨e :: es, by simpa [he, hit] using distinct, by simpa [ok] using good, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [he]
      · exact List.mem_cons_of_mem _ (covered _ hi)

-- Keep the descriptor bounds proof in the theorem type across the module boundary.
set_option backward.proofsInPublic true in
/-- Suppose the old table is valid and all its entries lie below the given height.
Suppose the new entries have distinct keys, lie at that height and replay their inputs.
Adding the new entries gives a valid table and preserves every stack through that height.
The heights separate the keys. Equal lower stacks preserve validity. -/
theorem ExpressionRoot.extend_height {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t es : ExpressionTable p) (n : Nat)
    (f : Nat → List Value → SubqueryRun) (valid : t.Valid base db initial)
    (low : ∀ e ∈ t, p.expansion.bodies[e.body].height < n)
    (unique : (es.map ExpressionEntry.key).Nodup)
    (layer : ∀ e ∈ es, p.expansion.bodies[e.body].height = n ∧
      e.Replays (p.levels base db initial t n) db initial f) :
    (es ++ t : ExpressionTable p).Valid base db initial ∧
      ∀ d ≤ n, p.levels base db initial (es ++ t) d = p.levels base db initial t d := by
  have same (d : Nat) (hd : d ≤ n) := p.levels_eq_of_filter base db initial (es ++ t) t n d hd
  have drop : (es.filter fun e => (p.expansion.bodies[e.body]'e.body.isLt).height < n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    rw [decide_eq_true_eq]
    exact Nat.not_lt_of_ge (Nat.le_of_eq (layer e mem).1.symm)
  have stacks (d : Nat) (hd : d ≤ n) :=
    same d hd (by rw [List.filter_append, drop, List.nil_append])
  refine ⟨⟨?_, ?_⟩, stacks⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨unique, valid.1, ?_⟩
    intro x hx y hy eq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have bodies := p.body_eq (List.getElem_mem e.body.isLt) (List.getElem_mem a.body.isLt)
      (congrArg Prod.fst eq)
    have heights := congrArg ExpressionBody.height bodies
    exact (Nat.ne_of_lt (low a ha)) (heights.symm.trans (layer e he).1)
  · intro e he
    dsimp only [ExpressionEntry.Valid]
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h, r⟩ := layer e he
      rw [h, stacks n (by omega)]
      exact ⟨r.1, r.2.1, r.2.2.1⟩
    · rw [stacks _ (Nat.le_of_lt (low e he))]
      exact valid.2 e he

end Belay.Sqlite.Model.Resolved
