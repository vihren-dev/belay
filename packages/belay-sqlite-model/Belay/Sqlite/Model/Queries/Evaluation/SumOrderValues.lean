import Belay.Sqlite.Model.Queries.Evaluation.SumOrderTest

set_option doc.verso true

namespace Belay.Sqlite.Model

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
      describes arranged p ((sumFold_fails_iff _ arrangedClasses {} rfl (by decide)).mpr leaves)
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

/-- A sufficient test that {lit}`SUM`, {lit}`AVG` and {lit}`TOTAL` reach one state over each order
of the values: each value is NULL or converts to an integer, and {name}`sumOrderTest` gives
{name}`RangeExit.never`. For example, it is true for {lit}`1, 2, 3`, and false for
{lit}`9223372036854775807, 1, -1` and for a list with a REAL. A false result does not decide: one
REAL alone has one order, but the test is false. -/
def sumStateCertain (values : List Value) : Bool :=
  values.all Value.sumIntegerClass && sumOrderTest values == some .never

/-- A sufficient test that {lit}`SUM` gives one value over each order of the values: the state is
certain
({name}`sumStateCertain`), or {name}`sumOrderTest` gives {name}`RangeExit.always`, so that each
order fails and the value of {lit}`SUM` is NULL. Whether the call fails is not part of the value:
{name}`Resolved.Aggregate.fails` reports it. A false result does not decide, as for
{name}`sumStateCertain`. -/
def sumValueCertain (values : List Value) : Bool :=
  sumStateCertain values || sumOrderTest values == some .always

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
