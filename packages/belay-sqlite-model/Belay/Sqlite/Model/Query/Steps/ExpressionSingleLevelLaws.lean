module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws

public section

set_option doc.verso true

/-! The readings supplied by a single level of an expression table. -/

namespace Belay.Sqlite.Model.Resolved
open Bags
/-- At a depth below all descriptors there is only one permitted stack. Induct on the depth. -/
private theorem blocked_levels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {n : Nat} {ls rs : List EvalContext}
    (blocked : ∀ b ∈ p.expansion.bodies, n ≤ b.height)
    (l : p.PermittedLevels base db initial n ls)
    (r : p.PermittedLevels base db initial n rs) : ls = rs := by
  induction n generalizing ls rs with
  | zero => exact l.trans r.symm
  | succ n ih =>
    obtain ⟨ls, f, hl, hf, _, rfl⟩ := l
    obtain ⟨rs, g, hr, hg, _, rfl⟩ := r
    obtain rfl := ih (fun b hb => Nat.le_of_succ_le (blocked b hb)) hl hr
    suffices f = g by cases this; rfl
    funext i row
    by_cases hit : ∃ b ∈ p.expansion.bodies, b.index = i
    · obtain ⟨b, hb, rfl⟩ := hit
      have tooHigh : ls.length ≤ b.height := (p.permitted_length hl) ▸ blocked b hb
      exact (ite_eq_left tooHigh ▸ (hf.2 b hb row).2).trans
        (ite_eq_left tooHigh ▸ (hg.2 b hb row).2).symm
    · have miss : ∀ b ∈ p.expansion.bodies, b.index ≠ i := fun b hb eq => hit ⟨b,hb,eq⟩
      exact (hf.1 i miss row).trans (hg.1 i miss row).symm

/-- Adding a context above a descriptor preserves its meaning. The drop removes this context. -/
private theorem meaning_cons {b : ExpressionBody} {ls : List EvalContext} (c : EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value))
    (fits : b.height < ls.length) : b.meaning (c :: ls) db initial key =
    b.meaning ls db initial key := by
  unfold ExpressionBody.meaning
  have shift : (c :: ls).length - (b.height + 1) = ls.length - (b.height + 1) + 1 := by
    simp; omega
  rw [shift, List.drop_succ_cons]
  split <;> first | rfl | apply ND.ext
  intro rank
  simp [fits, Nat.lt_trans fits (Nat.lt_succ_self _)]

/-- Once all descriptors fit, adding a context preserves the permitted lookups. Each body
selects the same suffix. -/
private theorem reads_cons {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) {ls : List EvalContext} (c : EvalContext)
    (fits : ∀ b ∈ p.expansion.bodies, b.height < ls.length)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial (c :: ls) f ↔ p.PermittedReads db initial ls f := by
  unfold ExpressionRoot.PermittedReads
  apply and_congr_right
  intro _
  apply forall_congr'
  intro b
  apply forall_congr'
  intro mem
  have fit := fits b mem
  simp [Nat.not_le_of_lt fit, Nat.not_le_of_lt (Nat.lt_trans fit (Nat.lt_succ_self _)),
    meaning_cons c db initial _ fit]

/-- Once all descriptors fit, adding any prefix preserves the permitted lookups. Apply the
one-context law to each element. -/
private theorem reads_append {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) {ls : List EvalContext} (prefix_ : List EvalContext)
    (fits : ∀ b ∈ p.expansion.bodies, b.height < ls.length)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial (prefix_ ++ ls) f ↔ p.PermittedReads db initial ls f := by
  induction prefix_ with
  | nil => rfl
  | cons c cs ih =>
    exact (reads_cons p db initial c (fun b hb => by
      have := fits b hb; simp; omega) f).trans ih

/-- If all descriptors have one height and the lower stack is permitted there, every higher
permitted stack repeats one permitted lookup above it. Conversely every such lookup
supplies the higher stack. Induct on the extra depth and apply coherence to every known
index. -/
theorem ExpressionRoot.single_level_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {h : Nat} {lower : List EvalContext}
    (same : ∀ b ∈ p.expansion.bodies, b.height = h)
    (permitted : p.PermittedLevels base db initial h lower)
    (extra : Nat) (ls : List EvalContext) :
    p.PermittedLevels base db initial (h + 1 + extra) ls ↔ ∃ f,
      p.PermittedReads db initial lower f ∧
        ls = List.replicate (extra + 1) {base with aggregates := [], subqueries := f} ++ lower := by
  have fit (b) (hb : b ∈ p.expansion.bodies) : b.height < lower.length := by
    rw [same b hb, p.permitted_length permitted]; omega
  induction extra generalizing ls with
  | zero =>
    constructor
    · rintro ⟨old, f, ok, reads, _, rfl⟩
      obtain rfl := blocked_levels p base db initial
        (fun b hb => Nat.le_of_eq (same b hb).symm) ok permitted
      exact ⟨f, reads, rfl⟩
    · rintro ⟨f, reads, rfl⟩
      refine ⟨lower, f, permitted, reads, ?_, rfl⟩
      intro b hb lt
      exact (Nat.lt_irrefl _ (same b hb ▸ lt)).elim
  | succ extra ih =>
    constructor
    · rintro ⟨old, f, ok, reads, coh, rfl⟩
      obtain ⟨g, allowed, rfl⟩ := (ih old).mp ok
      have eq : f = g := by
        funext i row
        by_cases hit : ∃ b ∈ p.expansion.bodies, b.index = i
        · obtain ⟨b,hb,rfl⟩ := hit
          exact coh b hb (by change b.height < h + 1 + extra; rw [same b hb]; omega) row
        · have miss : ∀ b ∈ p.expansion.bodies, b.index ≠ i := fun b hb eq => hit ⟨b,hb,eq⟩
          exact (reads.1 i miss row).trans (allowed.1 i miss row).symm
      cases eq
      exact ⟨f, allowed, rfl⟩
    · rintro ⟨f, allowed, rfl⟩
      let old := List.replicate (extra+1) {base with aggregates := [], subqueries := f} ++ lower
      refine ⟨old, f, (ih old).mpr ⟨f, allowed, rfl⟩,
        (reads_append p db initial _ fit f).mpr allowed, fun _ _ _ _ => rfl, rfl⟩
end Belay.Sqlite.Model.Resolved
