import Belay.Sqlite.Model.Queries.Steps.CallSteps

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The step of a min or max call has the results of the extremum class

The check of a member in the certificate ({name}`Aggregate.extremumMember`) asks for a value of
the operand that is not NULL and compares equal to the result of the call. The step of the
extremum class ({name}`minStep`, {name}`maxStep`) also permits NULL when each value is NULL. The
certificate gives that NULL without a member: the extremum of each arrangement is then NULL. So
the step of the call and the step of the extremum class permit the same results
({lit}`sameResults_min`, {lit}`sameResults_max`).
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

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
      memberCheck collation.compare (rows.map (operand.eval context)) value := rfl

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

/-- For each context, call and extremum step {lit}`step` such that
- the meaning of the call is the meaning of {lit}`step`,
- the form of {lit}`step` is {name}`Bag.ofList`, and it shows each value as the value itself,
- the run of {lit}`step` with a member is the member, and its check of a member on the rows is
  {name}`inExtremumClass` of the operand values under an oriented, transitive comparison
  {lit}`cmp`,
- the check of a member in the certificate is {name}`memberCheck` under {lit}`cmp`, and
- the value of the call with a choice is its member, or without one the extremum under
  {lit}`cmp` of the arranged operand values:

the step of the call has the results of {lit}`step` ({name}`Step.SameResults`). Proof sketch: a
member of the certificate is in the class ({name}`memberCheck_iff`); without a member, the
extremum of the arrangement is in the class ({name}`extremum_perm_inExtremumClass`). A member of
the class is the extremum, the run of the default choice, or passes the check. -/
theorem sameResults_extremum (context : EvalContext) (call : Aggregate) (operand : Expr)
    (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    (step : Step (List (List Value)) Value Value (Bag (List Value)) Value)
    (meaning : ∀ bag, callMeaning context call bag = step.meaning bag)
    (form : ∀ rows, step.form rows = Bag.ofList rows) (shown : ∀ value, step.shown value = value)
    (run : ∀ rows value, step.stepWith rows value = value)
    (valid : ∀ rows value,
      step.valid rows value = inExtremumClass cmp (rows.map (operand.eval context)) value)
    (check : ∀ rows value, call.extremumMember context rows value =
      memberCheck cmp (rows.map (operand.eval context)) value)
    (eval : ∀ rows (choice : CallChoice), call.eval context rows choice = choice.pick
      (extremum (fun a b => cmp a b == .lt) ((choice.arrange rows).map (operand.eval context)))) :
    Step.SameResults (callStep context call) step where
  meaning_eq rows := by rw [form]; exact meaning _
  sound rows choice ok := by
    have p := CallChoice.arrange_perm ok
    simp only [callStep, CallChoice.valid, Bool.and_eq_true] at ok
    refine ⟨call.eval context rows choice, ?_, by rw [shown, run]; rfl⟩
    rw [valid, eval]
    unfold CallChoice.pick
    cases e : choice.member with
    | none => exact extremum_perm_inExtremumClass cmp (p.map _)
    | some value =>
      have := ok.2
      simp only [e, Option.all_some, check] at this
      exact (memberCheck_iff cmp _ value).1 this
  covers rows value ok := by
    rw [valid] at ok
    rcases (memberCheck_iff cmp _ value).2 ok with e | m
    · refine ⟨{}, rfl, ?_⟩
      show call.eval context rows {} = step.shown (step.stepWith rows value)
      rw [shown, run, e, eval]
      rfl
    · refine ⟨{ member := some value }, ?_, ?_⟩
      · simp only [callStep, CallChoice.valid, Option.all_none, Option.all_some, check, m,
          Bool.and_self]
      · show call.eval context rows { member := some value } = step.shown (step.stepWith rows value)
        rw [shown, run, eval]
        rfl
  valid_default _ := rfl

/-- For each context, operand and collation: the step of {lit}`min` has the results of
{name}`minStep`. Proof sketch: {name}`sameResults_extremum` with {name}`extremumMember_min`. -/
theorem sameResults_min (context : EvalContext) (operand : Expr) (collation : Collation) :
    Step.SameResults (callStep context (.min operand collation))
      (minStep context operand collation) :=
  sameResults_extremum context _ operand collation.compare _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (extremumMember_min context operand collation)
    fun _ _ => rfl

/-- For each context, operand and collation: the step of {lit}`max` has the results of
{name}`maxStep`. Proof sketch: {name}`sameResults_extremum` with {name}`extremumMember_max` and
the opposite comparison ({name}`opposite_lt_eq_gt`). -/
theorem sameResults_max (context : EvalContext) (operand : Expr) (collation : Collation) :
    Step.SameResults (callStep context (.max operand collation))
      (maxStep context operand collation) :=
  haveI : Std.TransCmp fun a b => collation.compare b a := Std.TransCmp.opposite
  sameResults_extremum context _ operand (fun a b => collation.compare b a) _ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (extremumMember_max context operand collation) fun _ _ => by
      rw [opposite_lt_eq_gt]; rfl

end Belay.Sqlite.Model.Resolved
