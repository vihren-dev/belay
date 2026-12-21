module

import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Certificates.DecisionLaws
import Belay.Sqlite.Model.Values.Json.FunctionLaws
import all Belay.Sqlite.Model.Query.Calm.SumCertain
import all Belay.Sqlite.Model.Query.Eval.AggregateValueLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.SumBoundLaws
import all Belay.Sqlite.Model.Query.Eval.SumOrderValuesLaws
import all Belay.Sqlite.Model.Query.Eval.Summation
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.CallCertain
import all Belay.Sqlite.Model.Query.Steps.ExtremumClassLaws
import all Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.CallCertain
public import Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws

public section

set_option doc.verso true

/-! A valid choice realizes each permitted aggregate value. Certainty fixes that value. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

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
