module

public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.RunningSumLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.AggregateEvaluationLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.RunningSumLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-!
# When {lit}`SUM` fails, for one order of its inputs

{lit}`SUM` reads each input through {name}`Value.sumInput?`. This file proves, for one order of the
inputs: when each input is NULL or converts to an integer, {lit}`SUM` fails exactly when a running
sum of the integers leaves the 64-bit range ({name}`StaysWithin`). TEXT that reads as an integer
counts as that integer. This file also proves that an input that converts to a double
prevents the failure.
-/

/-- For all values {lit}`value` and {lit}`other` with the same {name}`Value.sumInput?`, and each
state: adding {lit}`value` gives the same state as adding {lit}`other`. Proof sketch:
{name}`SumState.add` reads its value only through {name}`Value.sumInput?`, so a rewrite with the
premise makes the two states equal. -/
theorem SumState.add_of_sumInput {value other : Value} (same : value.sumInput? = other.sumInput?)
    (state : SumState) : state.add value = state.add other := by
  unfold SumState.add; rw [same]

/-- For all values each of which is NULL or converts to an integer
({name}`Value.sumIntegerClass`), and each approximate state with the overflow flag and
at least one input: after the values, the state is still approximate with the flag and at least
one input. Proof sketch: induction on the values; NULL leaves the state, and an integer keeps the
flag ({name}`SumState.add_integer_overflowed`). -/
theorem sumFold_overflowed_classes (values : List Value)
    (classes : ∀ value ∈ values, value.sumIntegerClass = true) : ∀ state : SumState,
    state.approximate = true → state.overflow = true → state.count ≠ 0 →
    (values.foldl SumState.add state).approximate = true ∧
      (values.foldl SumState.add state).overflow = true ∧
      (values.foldl SumState.add state).count ≠ 0 := by
  induction values with
  | nil => exact fun state a o c => ⟨a, o, c⟩
  | cons head rest ih =>
    intro state approximate overflow count
    have later := ih fun value m => classes value (List.mem_cons_of_mem _ m)
    have headClass := classes head (List.mem_cons_self ..)
    unfold Value.sumIntegerClass at headClass
    rw [List.foldl_cons]
    split at headClass
    · simp at headClass
    · rename_i number input
      obtain ⟨a, o, c⟩ := SumState.add_integer_overflowed state number approximate overflow
      rw [SumState.add_of_sumInput (other := .integer number) (by rw [input]; rfl)]
      exact later _ a o (by omega)
    · rename_i input
      rw [show state.add head = state by unfold SumState.add; rw [input]]
      exact later state approximate overflow count

/-- {lit}`SUM` over integers, in one order. For all values each of which is NULL or converts to an
integer ({name}`Value.sumIntegerClass`), and each
state that is not approximate and whose sum is in the 64-bit range: the value of {lit}`SUM` after
the values is the {lit}`integer overflow` error if and only if some running sum of their
{name}`Value.sumWeight` from the sum of the state leaves the 64-bit range.
Proof sketch: induction on the values. NULL has the weight zero and leaves the state. An integer
whose new sum fits continues exactly ({name}`SumState.add_integer_exact`); the first integer whose
new sum does not fit sets the overflow flag, which stays ({name}`sumFold_overflowed_classes`). -/
theorem sumFold_fails_iff (values : List Value)
    (classes : ∀ value ∈ values, value.sumIntegerClass = true) : ∀ state : SumState,
    state.approximate = false → fitsInt64Range state.integerSum = true →
    ((values.foldl SumState.add state).sumValue.isNone = true ↔
      ¬ StaysWithin int64Minimum int64Maximum state.integerSum (values.map Value.sumWeight)) := by
  induction values with
  | nil =>
    intro state exact fits
    rw [List.foldl_nil, SumState.sumValue_isNone_iff, List.map_nil, staysWithin_nil,
      ← fitsInt64Range_iff]
    simp [exact, fits]
  | cons head rest ih =>
    intro state exact fits
    have later := ih fun value m => classes value (List.mem_cons_of_mem _ m)
    have headClass := classes head (List.mem_cons_self ..)
    rw [List.foldl_cons, List.map_cons, staysWithin_cons, ← fitsInt64Range_iff]
    unfold Value.sumIntegerClass at headClass
    split at headClass
    · simp at headClass
    · rename_i number input
      have weight : head.sumWeight = number := by unfold Value.sumWeight; rw [input]
      rw [SumState.add_of_sumInput (other := .integer number) (by rw [input]; rfl), weight]
      by_cases step : fitsInt64Range (state.integerSum + number) = true
      · rw [SumState.add_integer_exact state number exact step]
        simpa [fits] using
          later { state with count := state.count + 1, integerSum := state.integerSum + number }
            exact step
      · have leaves : fitsInt64Range (state.integerSum + number) = false := by simpa using step
        obtain ⟨a, o, c⟩ := SumState.add_integer_overflows state number exact leaves
        obtain ⟨a', o', c'⟩ := sumFold_overflowed_classes rest
          (fun value m => classes value (List.mem_cons_of_mem _ m)) _ a o (by omega)
        refine ⟨fun _ ⟨_, stays⟩ => step ?_,
          fun _ => (SumState.sumValue_isNone_iff _).mpr ⟨c', a', o'⟩⟩
        exact (fitsInt64Range_iff _).mpr (by simpa using stays 0)
    · rename_i input
      have weight : head.sumWeight = 0 := by unfold Value.sumWeight; rw [input]
      rw [show state.add head = state by unfold SumState.add; rw [input], weight, Int.add_zero]
      simpa [fits] using later state exact fits

/-- For each state that is not approximate only without the overflow flag, and each value: the
state after the value has the same property. Proof sketch: only an integer overflow sets the
flag, and it also makes the state approximate. -/
theorem SumState.add_keeps_flag (state : SumState) (value : Value)
    (flag : state.approximate = false → state.overflow = false) :
    (state.add value).approximate = false → (state.add value).overflow = false := by
  unfold SumState.add
  cases value.sumInput? with
  | none => exact flag
  | some input =>
    cases input with
    | integer n =>
      cases approximate : state.approximate
      · dsimp only
        split
        · exact fun _ => flag approximate
        · unfold SumState.startApproximate SumState.addInteger SumState.addDouble
          dsimp only
          split <;> split <;> simp
      · dsimp only
        unfold SumState.addInteger SumState.addDouble
        dsimp only
        split <;> simp
    | double f =>
      cases approximate : state.approximate <;> dsimp only
      · unfold SumState.startApproximate SumState.addDouble
        dsimp only
        split <;> simp
      · simp [SumState.addDouble]

/-- For all values of which some converts to a double, and each state that is not approximate
only without the overflow flag: after the values, the state has no overflow flag. Proof sketch:
the first double makes the state approximate without the flag
({name}`SumState.add_keeps_flag` before it), and {name}`sumFold_approximate_safe` after it. -/
theorem sumFold_no_flag_of_double (values : List Value)
    (double : values.all Value.sumIntegerClass = false) : ∀ state : SumState,
    (state.approximate = false → state.overflow = false) →
    (values.foldl SumState.add state).overflow = false := by
  induction values with
  | nil => simp at double
  | cons head rest ih =>
    intro state flag
    rw [List.foldl_cons]
    by_cases headClass : head.sumIntegerClass = true
    · exact ih (by simpa [headClass] using double) _ (state.add_keeps_flag head flag)
    · unfold Value.sumIntegerClass at headClass
      split at headClass
      · rename_i f input
        apply sumFold_approximate_safe <;> unfold SumState.add <;> rw [input] <;>
          cases approximate : state.approximate <;>
          simp [SumState.startApproximate, SumState.addDouble] <;>
          (try split) <;> simp [flag approximate]
      all_goals simp at headClass

/-- For each function {lit}`input` from rows to values and each list {lit}`rows` of which some input
converts to a double: for each arrangement of {lit}`rows`, the value of {lit}`SUM` over the inputs
in that order is not the {lit}`integer overflow` error. Proof sketch: the arrangement also has an
input that converts to a double ({name}`sumFold_no_flag_of_double`). -/
theorem sumOf_no_overflow_of_double {β : Type} (input : β → Value) (rows : List β)
    (double : (rows.map input).all Value.sumIntegerClass = false) :
    ∀ arranged : List β, arranged.Perm rows →
      (sumOf (arranged.map input)).sumValue.isNone = false := by
  intro arranged p
  have flag := sumFold_no_flag_of_double _ (by rw [(p.map input).all_eq]; exact double) {}
    fun _ => rfl
  apply Bool.eq_false_iff.mpr
  intro fails
  have overflow := ((SumState.sumValue_isNone_iff _).mp fails).2.2
  simp only [sumOf] at overflow
  simp [flag] at overflow

/-- The law of the test. For each function {lit}`input` from rows to values, list {lit}`rows` and
case {lit}`outcome`: if {name}`sumOrderTest` of the inputs gives {lit}`outcome`, then
{lit}`outcome` describes the arrangements of {lit}`rows` for the property "{lit}`SUM` over the
inputs in this order is the {lit}`integer overflow` error". No premise on the inputs is
necessary: when no input converts to a double, the test gives no case for a weight outside the
64-bit range. Proof sketch: with
an input that converts to a double, no order fails ({name}`sumOf_no_overflow_of_double`). Else, in
each order, {lit}`SUM` fails exactly when a running sum leaves the range
({name}`sumFold_fails_iff`), and {name}`rangeExit_describes` gives the case. -/
theorem sumOrderTest_describes {β : Type} (input : β → Value) (rows : List β) (outcome : RangeExit)
    (test : sumOrderTest (rows.map input) = some outcome) :
    outcome.Describes (fun arranged => (sumOf (arranged.map input)).sumValue.isNone = true)
      rows := by
  unfold sumOrderTest at test
  split at test
  · rename_i classes
    split at test
    · rename_i fits
      cases test
      have inRange : ∀ row ∈ rows,
          int64Minimum ≤ (input row).sumWeight ∧ (input row).sumWeight ≤ int64Maximum :=
        fun row member => (fitsInt64Range_iff _).mp
          (List.all_eq_true.mp fits _ (List.mem_map_of_mem member))
      have holds := rangeExit_describes int64Minimum int64Maximum 0
        (fun row => (input row).sumWeight) rows ((fitsInt64Range_iff 0).mp fitsInt64Range_zero) inRange
      rw [List.map_map]
      refine (RangeExit.describes_congr _ fun arranged p => ?_).mp holds
      have arrangedClasses : ∀ value ∈ arranged.map input, value.sumIntegerClass = true := by
        rw [← List.all_eq_true, (p.map input).all_eq]
        exact classes
      rw [sumOf, sumFold_fails_iff _ arrangedClasses {} rfl fitsInt64Range_zero, List.map_map]
      rfl
    · cases test
  · rename_i double
    cases test
    exact fun arranged p fails => by
      simp [sumOf_no_overflow_of_double input rows (by simpa using double) arranged p] at fails

/-- The test is exact. For each function {lit}`input`, list {lit}`rows` on whose inputs
{name}`sumOrderTest` gives some case, and each case {lit}`outcome`: the test gives {lit}`outcome`
if and only if {lit}`outcome` describes the arrangements of {lit}`rows` for the overflow of
{lit}`SUM`. Proof sketch: {name}`sumOrderTest_describes` and {name}`RangeExit.describes_unique`. -/
theorem sumOrderTest_eq_some_iff {β : Type} (input : β → Value) (rows : List β)
    (decided : (sumOrderTest (rows.map input)).isSome = true) (outcome : RangeExit) :
    sumOrderTest (rows.map input) = some outcome ↔
      outcome.Describes (fun arranged => (sumOf (arranged.map input)).sumValue.isNone = true)
        rows := by
  obtain ⟨found, test⟩ := Option.isSome_iff_exists.mp decided
  refine ⟨fun same => sumOrderTest_describes input rows outcome same, fun d => ?_⟩
  rw [test, RangeExit.describes_unique (sumOrderTest_describes input rows found test) d]

/-- The aggregate form. For each context, operand, list of rows and case {lit}`outcome`: if
{name}`sumOrderTest` of the operand values gives {lit}`outcome`, then {lit}`outcome` describes
the arrangements of the rows for the property "{name}`Resolved.Aggregate.fails` of {lit}`sum` over
this order". Proof sketch: {name}`Resolved.Aggregate.fails_sum` and
{name}`sumOrderTest_describes`. -/
theorem Resolved.Aggregate.sum_fails_describes (context : Resolved.EvalContext)
    (operand : Resolved.Expr) (rows : List (List Value)) (outcome : RangeExit)
    (test : sumOrderTest (rows.map (operand.eval context)) = some outcome) :
    outcome.Describes (fun arranged => (Aggregate.sum operand).fails context arranged = true)
      rows :=
  sumOrderTest_describes _ rows outcome test

/-!
# The exact test for the overflow of {lit}`SUM` over each order of its inputs

SQLite does not fix the order in which {lit}`SUM` reads the rows of a group. Over the integer
inputs of a group, the order decides whether a running sum leaves the 64-bit range and
{lit}`SUM` fails with {lit}`integer overflow`. {name}`sumOrderTest` gives one of three cases
from three sums of the inputs, and {name}`sumOrderTest_describes` proves the case for each
arrangement. An input that converts to a double makes {lit}`SUM` approximate, so no order fails
({name}`sumOf_no_overflow_of_double`), and the test gives {name}`RangeExit.never`.

The model does not bound a stored integer: {name}`Value.integer` holds each Lean integer, and
{name}`Value.sumInput?` gives it unchanged. So, when no input converts to a double, the test
itself checks that each weight is in the 64-bit range, and gives no case when one is outside. An
input that converts to a double comes first: then the test gives {name}`RangeExit.never` also when
a weight is outside the range.
-/

/-!
# The state of {lit}`SUM` when no order of its integer inputs overflows

When each input of {lit}`SUM` is NULL or converts to an integer and no running sum of the inputs
leaves the 64-bit range, the state of {lit}`SUM` after the inputs is exact: it holds the number
of inputs that are not NULL and the exact sum. Both are the same for each order of the inputs, so
{lit}`SUM`, {lit}`AVG` and {lit}`TOTAL` give one value over each arrangement of a group on which
{name}`sumOrderTest` gives {name}`RangeExit.never` ({lit}`sumOf_perm_of_never`).
-/

/-- {lit}`SUM` over integers that stay in the range, in one order. For all values each of which is
NULL or converts to an integer ({name}`Value.sumIntegerClass`), and each state that is not
approximate and from whose integer sum each running sum of the {name}`Value.sumWeight` of the
values stays in the 64-bit range ({name}`StaysWithin`): the state after the values is the state
with the count increased by the number of values that are not NULL and the integer sum increased
by the sum of the weights. Proof sketch: induction on the values. NULL leaves the state, and an
integer whose new sum fits continues exactly ({name}`SumState.add_integer_exact`). -/
theorem sumFold_of_staysWithin (values : List Value)
    (classes : ∀ value ∈ values, value.sumIntegerClass = true) : ∀ state : SumState,
    state.approximate = false →
    StaysWithin int64Minimum int64Maximum state.integerSum (values.map Value.sumWeight) →
    values.foldl SumState.add state = { state with
      count := state.count + values.countP (·.sumInput?.isSome),
      integerSum := state.integerSum + (values.map Value.sumWeight).sum } := by
  induction values with
  | nil => intro state _ _; simp
  | cons head rest ih =>
    intro state exact stays
    have later := ih fun value m => classes value (List.mem_cons_of_mem _ m)
    have headClass := classes head (List.mem_cons_self ..)
    rw [List.map_cons, staysWithin_cons] at stays
    rw [List.foldl_cons]
    unfold Value.sumIntegerClass at headClass
    split at headClass
    · simp at headClass
    · rename_i number input
      have weight : head.sumWeight = number := by unfold Value.sumWeight; rw [input]
      rw [weight] at stays
      have fits : fitsInt64Range (state.integerSum + number) = true :=
        (fitsInt64Range_iff _).mpr (by simpa using stays.2 0)
      rw [SumState.add_of_sumInput (other := .integer number) (by rw [input]; rfl),
        SumState.add_integer_exact state number exact fits,
        later { state with count := state.count + 1, integerSum := state.integerSum + number }
          exact stays.2]
      simp only [List.countP_cons, input, Option.isSome_some, List.map_cons, List.sum_cons,
        weight, ite_true, SumState.mk.injEq]
      exact ⟨by omega, by omega, trivial, trivial, trivial, trivial⟩
    · rename_i input
      have weight : head.sumWeight = 0 := by unfold Value.sumWeight; rw [input]
      rw [weight, Int.add_zero] at stays
      rw [show state.add head = state by unfold SumState.add; rw [input], later state exact stays.2]
      simp [input, weight]

/-- One state over each order. For each function {lit}`input` from rows to values and each list
{lit}`rows` such that each input is NULL or converts to an integer, and {name}`sumOrderTest` of the
inputs gives {name}`RangeExit.never`: for each arrangement of {lit}`rows`, the state of {lit}`SUM`
over the inputs in that order is the state over the inputs in the order of {lit}`rows`. So
{lit}`SUM`, {lit}`AVG` and {lit}`TOTAL` give the same value in each order. Proof sketch: no order
fails ({name}`sumOrderTest_describes`), so each running sum stays in the range
({name}`sumFold_fails_iff`), and the state holds the count and the sum
({name}`sumFold_of_staysWithin`), which a permutation keeps. -/
theorem sumOf_perm_of_never {β : Type} (input : β → Value) (rows : List β)
    (classes : (rows.map input).all Value.sumIntegerClass = true)
    (never : sumOrderTest (rows.map input) = some .never) :
    ∀ arranged : List β, arranged.Perm rows →
      sumOf (arranged.map input) = sumOf (rows.map input) := by
  have describes := sumOrderTest_describes input rows .never never
  dsimp only [RangeExit.Describes] at describes
  have state : ∀ arranged : List β, arranged.Perm rows → sumOf (arranged.map input) =
      (⟨(arranged.map input).countP (fun value => value.sumInput?.isSome),
        ((arranged.map input).map Value.sumWeight).sum, false, false, 0, 0⟩ : SumState) := by
    intro arranged p
    have arrangedClasses : ∀ value ∈ arranged.map input, value.sumIntegerClass = true := by
      rw [← List.all_eq_true, (p.map input).all_eq]
      exact classes
    have stays : StaysWithin int64Minimum int64Maximum 0
        ((arranged.map input).map Value.sumWeight) := Classical.byContradiction fun leaves =>
      describes arranged p ((sumFold_fails_iff _ arrangedClasses {} rfl fitsInt64Range_zero).mpr leaves)
    simpa [sumOf] using sumFold_of_staysWithin _ arrangedClasses {} rfl stays
  intro arranged p
  rw [state arranged p, state rows (.refl rows), (p.map input).countP_eq,
    int_sum_perm ((p.map input).map Value.sumWeight)]

/-- Each order fails. For each function {lit}`input` from rows to values and each list
{lit}`rows` on whose inputs {name}`sumOrderTest` gives {name}`RangeExit.always`: for each
arrangement of {lit}`rows`, {lit}`SUM` over the inputs in that order is the
{lit}`integer overflow` error. Proof sketch: for the case {name}`RangeExit.always`,
{name}`sumOrderTest_describes` gives that the value of {lit}`SUM` is missing
({name}`Option.isNone`) for each arrangement, and a missing option is
{lean}`(none : Option Value)`. -/
theorem sumOf_sumValue_of_always {β : Type} (input : β → Value) (rows : List β)
    (always : sumOrderTest (rows.map input) = some .always) :
    ∀ arranged : List β, arranged.Perm rows → (sumOf (arranged.map input)).sumValue = none :=
  fun arranged p => Option.isNone_iff_eq_none.mp
    (sumOrderTest_describes input rows .always always arranged p)

/-- For each list of values and each state: adding the values that are not NULL gives the same
state as adding all values, because {lit}`SUM` skips NULL. Proof sketch: induction on the values;
NULL has no input of {name}`Value.sumInput?`, so {name}`SumState.add` keeps the state. -/
theorem foldl_add_filter_notNull : ∀ (values : List Value) (state : SumState),
    (values.filter fun value => !value.isNull).foldl SumState.add state =
      values.foldl SumState.add state
  | [], _ => rfl
  | value :: rest, state => by
    cases null : value.isNull
    · simp [null, foldl_add_filter_notNull rest]
    · cases value <;> simp [Value.isNull] at null
      simpa [Value.isNull, SumState.add, Value.sumInput?] using foldl_add_filter_notNull rest state

namespace Resolved

/-- For each context, operand and list of rows on whose operand values {name}`sumValueCertain` is
true: for each arrangement of the rows, {lit}`SUM` gives the value that it gives on the rows. Proof
sketch: with a certain state, the states are equal ({name}`sumOf_perm_of_never`); else each order
fails ({name}`sumOf_sumValue_of_always`), and both values are NULL. -/
theorem Aggregate.sum_perm_of_certain (context : EvalContext) (operand : Expr)
    {rows : List (List Value)}
    (certain : sumValueCertain (rows.map (operand.eval context)) = true) :
    ∀ arranged : List (List Value), arranged.Perm rows →
      (Aggregate.sum operand).eval context arranged =
        (Aggregate.sum operand).eval context rows := by
  intro arranged p
  rw [Aggregate.eval_sum, Aggregate.eval_sum]
  simp only [sumValueCertain, sumStateCertain, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at certain
  rcases certain with ⟨classes, never⟩ | always
  · rw [sumOf_perm_of_never _ rows classes never arranged p]
  · rw [sumOf_sumValue_of_always _ rows always arranged p,
      sumOf_sumValue_of_always _ rows always rows (.refl rows)]

/-- For each context, operand and list of rows on whose operand values {name}`sumStateCertain` is
true: for each arrangement of the rows, {lit}`AVG` gives the value that it gives on the rows, and
so does {lit}`TOTAL`. Proof sketch: the states are equal ({name}`sumOf_perm_of_never`). -/
theorem Aggregate.avg_total_perm_of_certain (context : EvalContext) (operand : Expr)
    {rows : List (List Value)}
    (certain : sumStateCertain (rows.map (operand.eval context)) = true) :
    ∀ arranged : List (List Value), arranged.Perm rows →
      (Aggregate.avg operand).eval context arranged = (Aggregate.avg operand).eval context rows ∧
      (Aggregate.total operand).eval context arranged =
        (Aggregate.total operand).eval context rows := by
  intro arranged p
  simp only [sumStateCertain, Bool.and_eq_true, beq_iff_eq] at certain
  have same := sumOf_perm_of_never _ rows certain.1 certain.2 arranged p
  exact ⟨congrArg SumState.averageValue same, congrArg SumState.totalValue same⟩

end Resolved

end Belay.Sqlite.Model
