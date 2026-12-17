module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLinkLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableLayerLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Tables that cover the required keys supply the same expression reads. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- If the prefix contains a key and all its entries replay their inputs, a successful
read at that key gives the selected input. Equal normalized cells have one answer.
Use the first matching entry of the prefix. -/
theorem ExpressionRoot.read_covered {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (ls : List EvalContext) (es t : ExpressionTable p)
    (f : Nat → List Value → SubqueryRun) (b : ExpressionBody) (mem : b ∈ p.expansion.bodies)
    (row : List Value) (covered : (b.index, b.cells row) ∈ es.map ExpressionEntry.key)
    (replay : ∀ e ∈ es, e.Replays ls db initial f)
    (same : ∀ other, b.cells row = b.cells other → f b.index row = f b.index other)
    (safe : (p.read (es ++ t) db initial ls b.index row).fault = .none) :
    p.read (es ++ t) db initial ls b.index row = f b.index row := by
  let pred (e : ExpressionEntry p) := let a := (p.expansion.bodies[e.body]'e.body.isLt)
      a.index == b.index && e.cells == a.cells row
  obtain ⟨e, he, hk⟩ := List.mem_map.mp covered
  have bi := p.body_eq (List.getElem_mem e.body.isLt) mem (congrArg Prod.fst hk)
  change (p.expansion.bodies[e.body]'e.body.isLt) = b at bi
  have hc : e.cells = b.cells row := congrArg Prod.snd hk
  have exists_ : (es.find? pred).isSome := List.find?_isSome.mpr
    ⟨e, he, by simp only [pred, bi, hc, beq_self_eq_true, Bool.and_self]⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp exists_
  have hit : (es ++ t).find? pred = some a := by simp [List.find?_append, ha]
  have found := List.find?_some ha
  change (_ == _ && _ == _) = true at found
  obtain ⟨idx, cells⟩ := Bool.and_eq_true_iff.mp found
  have body := p.body_eq (List.getElem_mem a.body.isLt) mem (beq_iff_eq.mp idx)
  have cell : a.cells = b.cells row := (beq_iff_eq.mp cells).trans (congrArg (·.cells row) body)
  unfold read at safe ⊢
  rw [hit] at safe ⊢
  have matchInput := (replay a (List.mem_of_find?_eq_some ha)).2.2.2 safe
  change (p.expansion.bodies[a.body]'a.body.isLt) = b at body
  refine matchInput.trans ?_
  rw [body, cell]
  exact (same _ (b.cells_idem row).symm).symm

/-- At one row, two permitted reads agree when they agree at the current height and the
preceding contexts agree there. Coherence determines lower bodies, while both functions
return the same softened or empty input for tall or unknown indices. -/
theorem ExpressionRoot.agree_reads {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (n : Nat) (ls rs : List EvalContext)
    (f g : Nat → List Value → SubqueryRun) (row : List Value)
    (left : p.PermittedLevels base db initial (n+1)
      ({base with aggregates := [], subqueries := f} :: ls))
    (right : p.PermittedLevels base db initial (n+1)
      ({base with aggregates := [], subqueries := g} :: rs))
    (old : StackAgreesAt base ls rs row)
    (now : ∀ b ∈ p.expansion.bodies, b.height = n → f b.index row = g b.index row) :
    ∀ i, f i row = g i row := by
  obtain ⟨lower, f', lv, rd, coh, eq⟩ := left
  cases eq
  obtain ⟨lower', g', lv', rd', coh', eq'⟩ := right
  cases eq'
  intro i
  by_cases hit : ∃ b ∈ p.expansion.bodies, b.index = i
  · obtain ⟨b, hb, rfl⟩ := hit
    rcases Nat.lt_trichotomy b.height n with h | h | h
    · rw [coh b hb h row, coh' b hb h row]
      simpa only [List.headD_eq_head?_getD, List.head?_eq_getElem?] using (old 0).2.2.2.2 b.index
    · exact now b hb h
    · have a := (rd.2 b hb row).2
      have c := (rd'.2 b hb row).2
      simp only [ite_eq_left (show b.height ≥ ls.length by rw [permitted_length lv]; omega)] at a
      simp only [ite_eq_left (show b.height ≥ rs.length by rw [permitted_length lv']; omega)] at c
      exact a.trans c.symm
  · have miss : ∀ b ∈ p.expansion.bodies, b.index ≠ i := fun b hb eq => hit ⟨b, hb, eq⟩
    exact (rd.1 i miss row).trans (rd'.1 i miss row).symm

end Belay.Sqlite.Model.Resolved
