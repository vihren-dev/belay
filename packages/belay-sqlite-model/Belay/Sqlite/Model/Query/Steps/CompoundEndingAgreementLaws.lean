module

import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.CompoundFillAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundPrefixesLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundStepAgreementLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.CompoundRun
public import Belay.Sqlite.Model.Query.Steps.CompoundFillAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.CompoundPrefixesLaws

public section

set_option doc.verso true

/-! Agreement on successive prefixes determines the end of a compound query. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- When all prefixes through two successive lists agree, the prefixes through the first
list agree. Induct on the first list, keeping the suffix fixed. -/
theorem PrefixBags.takePrefix {cols a b choose}
    (xs ys : List (CompoundOperator × Nat)) {l r : List (List Value)}
    (h : PrefixBags cols a b choose (xs ++ ys) l r) :
    PrefixBags cols a b choose xs l r := by
  induction xs generalizing l r with
  | nil => exact h.start
  | cons step xs ih => obtain ⟨op,i⟩ := step; exact ⟨h.1, ih h.2⟩

/-- If definite operand endings fix their actual endings and row bags, and the prefix
bags agree for all steps in written order, each definite reference chain ending fixes
the actual ending. Move trailing UNION ALL terms to the direct chain, then apply the law
of the final set operator or the direct chain. -/
theorem chain_refines (a b : EvalContext) (cmp : Compound) (outer : List Value)
    (win : Option WindowCount) (rev : List (CompoundOperator × Nat)) (chain : List Nat)
    (choose : OperandChoices)
    (rows : ∀ i, (b.subqueries i outer).ending ≠ .may →
      (a.subqueries i outer).rows.Perm (b.subqueries i outer).rows)
    (ends : ∀ i, (b.subqueries i outer).ending.Refines (a.subqueries i outer).ending)
    (aligned : PrefixBags cmp.collations (fun i => (a.subqueries i outer).rows)
      (fun i => (b.subqueries i outer).rows) choose rev.reverse
      (a.subqueries cmp.first outer).rows (b.subqueries cmp.first outer).rows) :
    (chainEnd b cmp outer win rev chain).Refines (chainEnd a cmp outer win rev chain choose) := by
  induction rev generalizing chain with
  | nil =>
    cases win with
    | none => exact fun _ => rfl
    | some count => exact direct_refines a b outer count _ rows ends
  | cons step earlier ih =>
    obtain ⟨op,i⟩ := step
    rw [List.reverse_cons] at aligned
    cases op with
    | unionAll => exact ih _ (aligned.takePrefix earlier.reverse _)
    | union | except | intersect =>
      exact step_refines a b cmp outer win _ i earlier chain choose
        rows ends aligned

/-- Suppose parameters agree, definite reference operand endings fix their actual endings
and row bags, and each combined prefix has the same bag. Then every definite reference
compound ending fixes the actual ending. For an unordered compound use chain agreement.
For an ordered compound check the bound window and the success of all reached operands. -/
theorem Compound.ending_refines (a b : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (choose : OperandChoices) (params : a.parameters = b.parameters)
    (rows : ∀ i, (b.subqueries i outer).ending ≠ .may →
      (a.subqueries i outer).rows.Perm (b.subqueries i outer).rows)
    (ends : ∀ i, (b.subqueries i outer).ending.Refines (a.subqueries i outer).ending)
    (aligned : PrefixBags cmp.collations (fun i => (a.subqueries i outer).rows)
      (fun i => (b.subqueries i outer).rows) choose cmp.rest
      (a.subqueries cmp.first outer).rows (b.subqueries cmp.first outer).rows) :
    (cmp.ending b q outer).Refines (cmp.ending a q outer choose) := by
  unfold ending
  simp only [params]
  split
  · exact chain_refines a b cmp outer _ _ _ choose rows ends (by simpa using aligned)
  split
  · exact fun _ => rfl
  · split <;> rename_i cond
    · have good : _ := Bool.or_eq_true_iff.mp cond
      rcases good with zero | terms
      · simp [zero, RunEnd.Refines]
      · have ok : cmp.terms.all (fun i => (a.subqueries i outer).ending == .done) := by
          apply List.all_eq_true.mpr
          intro i mem
          have re := beq_iff_eq.mp (List.all_eq_true.mp terms i mem)
          rw [ends i (by simp [re]), re]; exact beq_iff_eq.mpr rfl
        simp [ok, RunEnd.Refines]
    · exact fun no => False.elim (no rfl)

end Belay.Sqlite.Model.Resolved
