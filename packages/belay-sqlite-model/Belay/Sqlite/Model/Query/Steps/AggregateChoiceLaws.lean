module

public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.ExtremumLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Certificates.DecisionLaws
import Belay.Sqlite.Model.Values.Json.FunctionLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.AggregateEvaluationLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.RunningSumLaws
import all Belay.Sqlite.Model.Query.Eval.SumOrderLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExtremumLaws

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

/-! A valid choice realizes each permitted aggregate value. Certainty fixes that value. -/

/-- For each context, group, extremum call and value, the class of the mapped operands permits
the value exactly when a valid choice evaluates to it. The comparison and operand must describe
the call's member test and its evaluator.
Proof sketch: the default evaluates to a member on each arrangement. Each other member can be
specified explicitly. -/
private theorem extremum_exact (context : EvalContext) (rows : List (List Value))
    (call : Aggregate) (operand : Expr) (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    (check : ∀ v, call.extremumMember context rows v =
      memberCheck cmp (rows.map (operand.eval context)) v)
    (eval : ∀ choice : CallChoice, call.eval context rows choice = choice.pick
      (extremum (fun a b => cmp a b == .lt) ((choice.arrange rows).map (operand.eval context))))
    (value : Value) :
    extremumClass cmp ((Bag.ofList rows).map (operand.eval context)) value ↔
      ∃ choice : CallChoice, choice.valid context rows call = true ∧
        call.eval context rows choice = value := by
  rw [Bag.map_ofList, ← inExtremumClass_iff]
  constructor
  · intro member
    rcases (memberCheck_iff cmp _ value).2 member with same | exactMember
    · exact ⟨{}, rfl, (eval {}).trans same.symm⟩
    · exact ⟨{ member := some value }, by simpa [CallChoice.valid, check] using exactMember,
        eval _⟩
  · rintro ⟨choice, valid, rfl⟩
    rw [eval]
    have perm := CallChoice.arrange_perm valid
    unfold CallChoice.pick
    cases hm : choice.member with
    | none => exact extremum_perm_inExtremumClass cmp (perm.map _)
    | some value =>
      exact (memberCheck_iff cmp _ value).1 (by
        simpa [CallChoice.valid, hm, check] using (Bool.and_eq_true_iff.mp valid).2)

/-- A call permits a value on the bag of any group exactly when a valid choice for the group
evaluates to that value.
Proof sketch: for an extremum use its class. For each other call the witness is an arrangement
of the rows, and its validity is the permutation check. -/
theorem callMeaning_iff (context : EvalContext) (rows : List (List Value))
    (call : Aggregate) (value : Value) :
    callMeaning context call (Bag.ofList rows) value ↔
      ∃ choice : CallChoice, choice.valid context rows call = true ∧
        call.eval context rows choice = value := by
  have orders (c : Aggregate)
      (eval : ∀ choice : CallChoice, c.eval context rows choice =
        c.eval context (choice.arrange rows)) :
      (Bag.ofList rows).aggregate (fun l => c.eval context l) value ↔
        ∃ choice : CallChoice, choice.valid context rows c = true ∧
          c.eval context rows choice = value := by
    rw [Bag.aggregate_iff]
    constructor
    · rintro ⟨arranged, perm, rfl⟩
      exact ⟨{ rows := some arranged }, by
        simpa [CallChoice.valid] using List.isPerm_iff.mpr (Bag.arrange_ofList_iff.mp perm), eval _⟩
    · rintro ⟨choice, valid, rfl⟩
      exact ⟨_, Bag.arrange_ofList_iff.mpr (CallChoice.arrange_perm valid), eval _⟩
  cases call
  case min operand collation =>
    exact extremum_exact context rows _ operand collation.compare
      (extremumMember_min context operand collation rows) (fun _ => rfl) value
  case max operand collation =>
    haveI : Std.TransCmp (fun a b => collation.compare b a) := Std.TransCmp.opposite
    exact extremum_exact context rows _ operand _
      (extremumMember_max context operand collation rows)
      (fun _ => by rw [opposite_lt_eq_gt]; rfl) value
  all_goals exact orders _ (fun _ => rfl)

/-- If the retained keys of a list are all equal, a permutation has the same retained keys.
Applying a function of these keys gives the same value after either arrangement.
Proof sketch: filtering and mapping preserve permutation. Equal keys fix the resulting list. -/
private theorem kept_perm {α K V : Type} [BEq K] [LawfulBEq K] (item : α → K)
    (keep : K → Bool) (finish : List K → V) (skips : ∀ xs, finish (xs.filter keep) = finish xs)
    {rows arranged : List α}
    (equal : Certificates.allEqual (rows.filterMap fun row => Option.guard keep (item row)) =
      true) (perm : arranged.Perm rows) :
    finish (arranged.map item) = finish (rows.map item) := by
  have kept (l : List α) : l.filterMap (fun x => Option.guard keep (item x)) =
      (l.map item).filter keep := by rw [← List.filterMap_eq_filter, List.filterMap_map]; rfl
  rw [← skips, ← skips (rows.map item), ← kept, ← kept]
  exact congrArg finish (Certificates.eq_of_perm_of_allEqual equal (perm.filterMap _))

/-- If the call's certainty test passes, every permitted value equals the default value.
Proof sketch: extrema have one exact representation. For the other calls, permutations
preserve counts, the retained operands, or the sum state established by the numeric tests. -/
theorem eq_of_callMeaning_of_certain (context : EvalContext) (rows : List (List Value))
    (call : Aggregate) (certain : callCertain context call rows = true) {value : Value}
    (member : callMeaning context call (Bag.ofList rows) value) :
    value = call.eval context rows := by
  cases call <;> simp only [callMeaning, Bag.map_ofList, Bag.aggregate_iff] at member
  case min operand collation =>
    exact eq_extremum_of_certain _ certain ((inExtremumClass_iff ..).mpr member)
  case max operand collation =>
    haveI : Std.TransCmp (fun a b => collation.compare b a) := Std.TransCmp.opposite
    have result := eq_extremum_of_certain _ certain ((inExtremumClass_iff ..).mpr member)
    rw [opposite_lt_eq_gt] at result
    exact result
  all_goals obtain ⟨arranged, order, rfl⟩ := member; have perm := Bag.arrange_ofList_iff.mp order
  case countRows => exact Aggregate.countRows_perm context perm
  case count operand => exact Aggregate.count_perm context operand perm
  case sum operand =>
    rcases Bool.or_eq_true_iff.mp certain with equal | sum
    · exact kept_perm (operand.eval context) _ (fun xs => ((sumOf xs).sumValue).getD .null)
        (fun _ => by rw [sumOf, sumOf, foldl_add_filter_notNull]) equal perm
    · exact Aggregate.sum_perm_of_certain context operand sum _ perm
  case avg operand =>
    rcases Bool.or_eq_true_iff.mp certain with equal | sum
    · exact kept_perm (operand.eval context) _ (fun xs => (sumOf xs).averageValue)
        (fun _ => by rw [sumOf, sumOf, foldl_add_filter_notNull]) equal perm
    · exact (Aggregate.avg_total_perm_of_certain context operand sum _ perm).1
  case total operand =>
    rcases Bool.or_eq_true_iff.mp certain with equal | sum
    · exact kept_perm (operand.eval context) _ (fun xs => (sumOf xs).totalValue)
        (fun _ => by rw [sumOf, sumOf, foldl_add_filter_notNull]) equal perm
    · exact (Aggregate.avg_total_perm_of_certain context operand sum _ perm).2
  case groupConcat operand separator =>
    exact kept_perm (fun row : List Value =>
      (operand.eval context row, separator.map (Expr.eval context row)))
      (fun p => !p.1.isNull) groupConcatValue
      (fun _ => by rw [groupConcatValue, groupConcatValue, concatRows_filter])
      certain perm
  case jsonGroupObject label expr binary =>
    exact kept_perm (fun row => (label.eval context row, expr.eval context row,
      expr.givesJson context row)) _ (fun xs => Json.groupOutput binary (Json.groupObject xs))
      (fun _ => by rw [Json.groupObject_filter]) certain perm
  case jsonGroupArray operand binary =>
    exact kept_perm (fun row => (operand.eval context row, operand.givesJson context row)) _
      (fun xs => Json.groupOutput binary (Json.groupArray xs))
      (fun xs => by rw [List.filter_eq_self.mpr fun _ _ => rfl]) certain perm

end Belay.Sqlite.Model.Resolved
