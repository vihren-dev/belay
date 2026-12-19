module

import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Steps.CompoundDistinctLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundListingLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.CompoundRun
public import Belay.Sqlite.Model.Query.Eval.FixedOperands
public import Belay.Sqlite.Model.Query.Eval.NestedCompound

public section

set_option doc.verso true

/-! The bag of rows after each prefix of a compound query. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For the empty operator list the two starting row lists must be permutations.
For a nonempty list the starting rows must be permutations, and the same condition must
hold after combining the next inputs with the actual and default operator choices. -/
def PrefixBags (cols : List Collation) (actual reference : Nat → List (List Value))
    (choose : OperandChoices) : List (CompoundOperator × Nat) →
      List (List Value) → List (List Value) → Prop
  | [], l, r => l.Perm r
  | (op,i) :: tail, l, r => l.Perm r ∧ PrefixBags cols actual reference choose tail
      (op.combine cols l (actual i) (choose i op)) (op.combine cols r (reference i))

/-- For every operator list, {name}`PrefixBags` implies that the starting rows are
permutations. Both the empty and the nonempty list require this condition. -/
theorem PrefixBags.start {cols a b choose terms l r}
    (h : PrefixBags cols a b choose terms l r) : l.Perm r := by
  cases terms with
  | nil => exact h
  | cons step _ => cases step; exact h.1

/-- For every numbered operator list, assume the following conditions.

* Each supplied operand bag agrees with its actual input. An absent input requires nothing.
* Index lookup selects the operator choice at each corresponding position.
* The starting rows are permutations, and the actual fold accepts the choices.
* The reference rows pass {name}`fixedPrefixes`.

Then the two lists of starting rows and every pair of combined prefixes have equal bags.
Induct over the operators. A valid choice belongs to the single bag given by representative
certainty. An empty left side of EXCEPT or INTERSECT makes a missing right input irrelevant. -/
theorem prefixBags_of_numberTerms (cols : List Collation) (a : Nat → List (List Value))
    (input : Nat → Option (List (List Value)))
    (same : ∀ i rows, input i = some rows → (a i).Perm rows)
    (ops : List CompoundOperator) (start : Nat)
    (choices : CompoundChoices ops) (choose : OperandChoices)
    (lookup : ∀ j op, choose (start+j) op = CompoundChoices.atPosition ops choices j op)
    (left right : List (List Value)) (perm : left.Perm right)
    (ok : (combinedRows cols a CompoundOperator.validChoice (numberTerms ops start).val
      ((numberTerms ops start).property.symm ▸ choices) (left,true)).2)
    (certain : fixedPrefixes cols input (numberTerms ops start).val right) :
    PrefixBags cols a (fun i => (input i).getD []) choose
      (numberTerms ops start).val left right := by
  induction ops generalizing start left right with
  | nil => exact perm
  | cons op ops ih =>
    let terms := numberTerms ops (start+1)
    have first : choose start op = choices.1 := by
      simpa [CompoundChoices.atPosition] using lookup 0 op
    have later (j op') : choose (start+1+j) op' =
        CompoundChoices.atPosition ops choices.2 j op' := by
      simpa [Nat.add_assoc, Nat.add_comm 1 j, CompoundChoices.atPosition] using lookup (j+1) op'
    have pair : ((numberTerms (op :: ops) start).property.symm ▸ choices) =
        (choices.1, terms.property.symm ▸ choices.2) := by
      have gen {tail : List (CompoundOperator × Nat)} (h : compoundOperators tail = ops) :
          (congrArg (op :: ·) h).symm ▸ choices = (choices.1, h.symm ▸ choices.2) := by
        cases h; rfl
      exact gen terms.property
    rw [pair] at ok
    let l := op.combine cols left (a start) choices.1
    let b := fun i => (input i).getD []
    let r := op.combine cols right (b start)
    let valid := op.validChoice left (a start) choices.1
    change (combinedRows cols a CompoundOperator.validChoice terms.val
      (terms.property.symm ▸ choices.2) (l,true && valid)).2 = true at ok
    have flags {ts : List (CompoundOperator × Nat)} (read : Nat → List (List Value))
        (test : (o : CompoundOperator) → List (List Value) → List (List Value) →
          OperatorChoice o → Bool)
        (c : CompoundChoices (compoundOperators ts)) (rows : List (List Value)) (flag : Bool)
        (pass : (combinedRows cols read test ts c (rows,flag)).2) : flag = true := by
      induction ts generalizing rows flag with
      | nil => exact pass
      | cons step rest ih => exact (Bool.and_eq_true_iff.mp
          (ih c.2 _ _ pass)).1
    have checked : valid := by simpa using flags _ _ _ _ _ ok
    change (_ && fixedPrefixes cols input terms.val r) = true at certain
    obtain ⟨step, tail⟩ := Bool.and_eq_true_iff.mp certain
    have allowed := op.meaning_of_validChoice cols left (a start) choices.1 checked
    rw [Bag.ofList_eq_iff.mpr perm] at allowed
    have stable : l.Perm r := by
      cases h : input start with
      | some rs =>
        have keep : op.keepsCertain cols right rs := by simpa [b,h] using step
        rw [Bag.ofList_eq_iff.mpr (same start rs h),
          op.meaning_of_certain cols right rs keep] at allowed
        simpa [r,b,h] using Bag.ofList_eq_iff.mp allowed
      | none =>
        have skip : (op = .except ∨ op = .intersect) ∧ right = [] := by simpa [h,b] using step
        obtain ⟨opEq,rfl⟩ := skip
        obtain rfl | rfl := opEq <;>
          rw [CompoundOperator.meaning_of_certain _ cols [] (a start) (by rfl)] at allowed <;>
          exact Bag.ofList_eq_iff.mp allowed
    exact ⟨perm, by
      rw [first]
      apply ih (start+1) choices.2 later l r stable _ tail
      simpa only [checked, Bool.and_true] using ok⟩

end Belay.Sqlite.Model.Resolved
