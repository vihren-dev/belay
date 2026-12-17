module

import all Belay.Sqlite.Model.Query.Eval.AggregateValueLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.ExtremumClassLaws
import all Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws

public section

set_option doc.verso true

/-! Aggregate choices connect the evaluator to bag arrangements and extremum classes. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- All values permitted by an aggregate call. For a minimum or maximum, choose a value
from {name}`extremumClass`. For each other call, evaluate one arrangement with
{name}`Bag.aggregate`. For example, count returns the same integer on every arrangement. -/
def callMeaning (context : EvalContext) : Aggregate → Bag (List Value) → ND Value
  | .min operand collation, rows =>
    extremumClass collation.compare (rows.map (operand.eval context))
  | .max operand collation, rows =>
    extremumClass (fun a b => collation.compare b a) (rows.map (operand.eval context))
  | call@.countRows, rows | call@(.count _), rows | call@(.sum _), rows
  | call@(.avg _), rows | call@(.total _), rows | call@(.jsonGroupArray ..), rows
  | call@(.jsonGroupObject ..), rows | call@(.groupConcat ..), rows =>
    rows.aggregate (fun group => call.eval context group)

/-- For each context, list of rows, call and choice that is valid for the call on the rows: the
rows that the choice arranges ({name}`CallChoice.arrange`) are a permutation of the rows. Proof
sketch: without an arrangement, the rows are a permutation of themselves; with one, the check of
the arrangement in {name}`CallChoice.valid` gives the permutation. -/
theorem CallChoice.arrange_perm {context : EvalContext} {rows : List (List Value)}
    {call : Aggregate} {choice : CallChoice} (valid : choice.valid context rows call = true) :
    (choice.arrange rows).Perm rows := by
  unfold CallChoice.arrange
  unfold CallChoice.valid at valid
  cases e : choice.rows with
  | none => exact .refl rows
  | some l => exact List.isPerm_iff.mp (by simp_all)

/-- For each context and two lists of rows that are permutations of each other: {lit}`count(*)`
gives the same value on both. Proof sketch: the value is the length, and permutations have the
same length. -/
theorem Aggregate.countRows_perm (context : EvalContext) {l m : List (List Value)}
    (p : l.Perm m) : Aggregate.countRows.eval context l = Aggregate.countRows.eval context m := by
  change Value.integer l.length = Value.integer m.length
  rw [p.length_eq]

/-- For each context, operand and two lists of rows that are permutations of each other:
{lit}`count(x)` gives the same value on both. Proof sketch: the value is the length of the rows
on which the operand is not NULL; the filter of a permutation is a permutation of the filter,
so the lengths are equal. -/
theorem Aggregate.count_perm (context : EvalContext) (operand : Expr) {l m : List (List Value)}
    (p : l.Perm m) : (Aggregate.count operand).eval context l =
      (Aggregate.count operand).eval context m := by
  change Value.integer (l.filter _).length = Value.integer (m.filter _).length
  rw [(p.filter _).length_eq]

/-- For each collation: the test {lit}`compare b a == .lt` of the opposite comparison is the test
{lit}`compare a b == .gt` of {lit}`max`. Proof sketch: orientation turns {lit}`compare b a` into
the swap of {lit}`compare a b`, and the swap is {lean}`Ordering.lt` exactly when the comparison
is {lean}`Ordering.gt`. -/
theorem opposite_lt_eq_gt (collation : Collation) :
    (fun a b => collation.compare b a == .lt) = fun a b => collation.compare a b == .gt := by
  funext a b
  rw [Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := b) (b := a)]
  cases collation.compare a b <;> rfl

/-- The check of a member of the certificate for the extremum class under {lit}`cmp`: the value
is not NULL, it compares equal to the extremum of the values, and it is one of the values. -/
def memberCheck (cmp : Value → Value → Ordering) (values : List Value) (value : Value) : Bool :=
  !value.isNull && cmp value (extremum (fun a b => cmp a b == .lt) values) == .eq &&
    values.contains value

/-- For each comparison that is oriented and transitive, list of values and value:
- if the value passes {name}`memberCheck`, it is in the extremum class ({name}`inExtremumClass`);
- if the value is in the extremum class, it is the extremum or it passes {name}`memberCheck`.

Proof sketch: {name}`inExtremumClass_iff_compare`; in its NULL case each value is NULL, so the
extremum is NULL ({name}`extremum_spec`). -/
theorem memberCheck_iff (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    (values : List Value) (value : Value) :
    (memberCheck cmp values value = true → inExtremumClass cmp values value = true) ∧
      (inExtremumClass cmp values value = true →
        value = extremum (fun a b => cmp a b == .lt) values ∨
          memberCheck cmp values value = true) := by
  rw [inExtremumClass_iff_compare]
  refine ⟨fun h => .inr ?_, ?_⟩
  · simp only [memberCheck, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.contains_iff_mem] at h
    exact ⟨h.2, h.1.1, h.1.2⟩
  · rintro (⟨rfl, nulls⟩ | ⟨m, n, e⟩)
    · exact .inl (Value.eq_null_of_isNull ((extremum_spec (cmp := cmp) values).1.mpr nulls)).symm
    · exact .inr (by simp [memberCheck, m, n, e])

/-- For each collation and all values {lit}`a` and {lit}`b`: {lit}`a` compares equal to {lit}`b`
exactly when {lit}`b` compares equal to {lit}`a`. Proof sketch: orientation. -/
theorem compare_eq_beq_comm (collation : Collation) (a b : Value) :
    (collation.compare a b == .eq) = (collation.compare b a == .eq) := by
  rw [Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := a) (b := b)]
  cases collation.compare b a <;> rfl

/-- For each context, operand, collation, list of rows and value: the check of a member of
{lit}`min` in the certificate is {name}`memberCheck` under the comparison of the collation. Proof
sketch: both sides unfold to the same Boolean expression, by reduction. -/
theorem extremumMember_min (context : EvalContext) (operand : Expr) (collation : Collation)
    (rows : List (List Value)) (value : Value) :
    (Aggregate.min operand collation).extremumMember context rows value =
      memberCheck collation.compare (rows.map (operand.eval context)) value := by rfl

/-- For each context, operand, collation, list of rows and value: the check of a member of
{lit}`max` in the certificate is {name}`memberCheck` under the opposite comparison of the
collation. Proof sketch: {name}`opposite_lt_eq_gt` and {name}`compare_eq_beq_comm`. -/
theorem extremumMember_max (context : EvalContext) (operand : Expr) (collation : Collation)
    (rows : List (List Value)) (value : Value) :
    (Aggregate.max operand collation).extremumMember context rows value =
      memberCheck (fun a b => collation.compare b a) (rows.map (operand.eval context)) value := by
  unfold memberCheck
  rw [opposite_lt_eq_gt]
  show (!value.isNull && collation.compare value (extremum _ _) == .eq && _) = _
  rw [compare_eq_beq_comm collation value]
  rfl

end Belay.Sqlite.Model.Resolved
