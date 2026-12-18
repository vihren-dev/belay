module

public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws

public section

set_option doc.verso true

/-! The integer overflow of {lit}`SUM`: over integers and NULLs, {lit}`SUM` fails exactly when
the exact sum of some first part of the inputs leaves the 64-bit range. -/

namespace Belay.Sqlite.Model

/-- The integers among values, in order; NULL and every other value leave no integer. -/
def integerCells (values : List Value) : List Int :=
  values.filterMap fun
    | .integer value => some value
    | .null | .real _ | .text _ | .blob _ => none

/-- For every state and integer, if the state is not approximate and the sum after the addition fits in 64 bits,
adding the integer increments the input count and adds the integer to the exact sum. All other fields stay the same.
Proof sketch: unfold {name}`SumState.add`; the input of an integer is the integer. -/
theorem SumState.add_integer_exact (state : SumState) (value : Int) (exact : state.approximate = false)
    (fits : fitsInt64Range (state.integerSum + value) = true) :
    state.add (.integer value) = { state with count := state.count + 1, integerSum := state.integerSum + value } := by
  simp [SumState.add, Value.sumInput?, exact, fits]

/-- For every state and integer: adding an integer to an approximate state with the overflow flag keeps both. Proof
sketch: unfold {name}`SumState.add`; {name}`SumState.addInteger` changes only the sums. -/
theorem SumState.add_integer_overflowed (state : SumState) (value : Int) (approximate : state.approximate = true)
    (overflow : state.overflow = true) :
    (state.add (.integer value)).approximate = true ∧ (state.add (.integer value)).overflow = true ∧
      (state.add (.integer value)).count = state.count + 1 := by
  simp [SumState.add, Value.sumInput?, approximate, SumState.addInteger, SumState.addDouble, overflow]
  split <;> simp

/-- For every state and integer: adding an integer to a state that is not approximate, when the new sum leaves the
64-bit range, gives an approximate state with the overflow flag and one more input. Proof sketch: unfold
{name}`SumState.add`; the state starts the approximate sum, sets the flag, and adds the integer in doubles. -/
theorem SumState.add_integer_overflows (state : SumState) (value : Int) (exact : state.approximate = false)
    (leaves : fitsInt64Range (state.integerSum + value) = false) :
    (state.add (.integer value)).approximate = true ∧ (state.add (.integer value)).overflow = true ∧
      (state.add (.integer value)).count = state.count + 1 := by
  have key : ∀ (state : SumState) (value : Int),
      (({ state.startApproximate with overflow := true }).addInteger value).approximate = true ∧
      (({ state.startApproximate with overflow := true }).addInteger value).overflow = true ∧
      (({ state.startApproximate with overflow := true }).addInteger value).count = state.count := fun state value => by
    unfold SumState.startApproximate SumState.addInteger SumState.addDouble
    dsimp only
    split <;> split <;> simp
  have := key { state with count := state.count + 1 } value
  simpa [SumState.add, Value.sumInput?, exact, leaves] using this

/-- For every integers and state that is approximate with the overflow flag: adding the integers one by one keeps the
state approximate with the flag, and counts each integer. Proof sketch: induction on the integers with
{name}`SumState.add_integer_overflowed`. -/
theorem sumFold_overflowed (ints : List Int) : ∀ state : SumState, state.approximate = true → state.overflow = true →
    (ints.foldl (fun state value => state.add (.integer value)) state).approximate = true ∧
    (ints.foldl (fun state value => state.add (.integer value)) state).overflow = true ∧
    (ints.foldl (fun state value => state.add (.integer value)) state).count = state.count + ints.length := by
  induction ints with
  | nil => intro state approximate overflow; exact ⟨approximate, overflow, rfl⟩
  | cons head rest induction =>
    intro state approximate overflow
    obtain ⟨stepApproximate, stepOverflow, stepCount⟩ := SumState.add_integer_overflowed state head approximate overflow
    obtain ⟨rApproximate, rOverflow, rCount⟩ := induction _ stepApproximate stepOverflow
    exact ⟨rApproximate, rOverflow, by rw [List.foldl_cons, rCount, stepCount, List.length_cons]; omega⟩

/-- For every integers and state that is not approximate and whose sum fits in 64 bits, with the integers added one by
one: the state counts each integer; if some first part of the integers, added to the sum of the state, leaves the 64-bit
range, the state is approximate with the overflow flag; and if no first part does, the state is not approximate.
Proof sketch: induction on the integers; a sum that fits goes on exactly
({name}`SumState.add_integer_exact`), and the first sum that does not fit starts the approximate sum with the flag
({name}`SumState.add_integer_overflows`), which stays ({name}`sumFold_overflowed`). -/
theorem sumFold_integers (ints : List Int) : ∀ state : SumState, state.approximate = false →
    fitsInt64Range state.integerSum = true →
    (ints.foldl (fun state value => state.add (.integer value)) state).count = state.count + ints.length ∧
    ((∃ k, fitsInt64Range (state.integerSum + (ints.take k).sum) = false) →
      (ints.foldl (fun state value => state.add (.integer value)) state).approximate = true ∧
      (ints.foldl (fun state value => state.add (.integer value)) state).overflow = true) ∧
    ((∀ k, fitsInt64Range (state.integerSum + (ints.take k).sum) = true) →
      (ints.foldl (fun state value => state.add (.integer value)) state).approximate = false) := by
  induction ints with
  | nil =>
    intro state exact fits
    refine ⟨rfl, fun ⟨k, leaves⟩ => by simp_all, fun _ => exact⟩
  | cons head rest induction =>
    intro state exact fits
    by_cases step : fitsInt64Range (state.integerSum + head) = true
    · obtain ⟨count, overflows, stays⟩ := induction { state with count := state.count + 1, integerSum := state.integerSum + head }
        exact step
      rw [List.foldl_cons, SumState.add_integer_exact state head exact step]
      refine ⟨by rw [count]; simp; omega, fun ⟨k, leaves⟩ => overflows ?_, fun all => stays ?_⟩
      · cases k with
        | zero => simp_all
        | succ k => exact ⟨k, by simpa [Int.add_assoc] using leaves⟩
      · intro k
        simpa [Int.add_assoc] using all (k + 1)
    · have leaves : fitsInt64Range (state.integerSum + head) = false := by simpa using step
      obtain ⟨stepApproximate, stepOverflow, stepCount⟩ := SumState.add_integer_overflows state head exact leaves
      obtain ⟨rApproximate, rOverflow, rCount⟩ := sumFold_overflowed rest _ stepApproximate stepOverflow
      rw [List.foldl_cons]
      refine ⟨by rw [rCount, stepCount, List.length_cons]; omega, fun _ => ⟨rApproximate, rOverflow⟩, fun all => ?_⟩
      have first := all 1
      simp [leaves] at first

/-- For every values that are all NULL or integers, and every state: adding the values to the state one by one is
adding their integers, because {lit}`SUM` skips NULL. Proof sketch: induction on the values; a NULL leaves the state. -/
theorem foldl_add_integerCells (values : List Value) (cells : ∀ value ∈ values, value = .null ∨ ∃ number, value = .integer number) :
    ∀ state : SumState, values.foldl SumState.add state =
      (integerCells values).foldl (fun state number => state.add (.integer number)) state := by
  induction values with
  | nil => intro state; rfl
  | cons head rest induction =>
    intro state
    have restCells : ∀ value ∈ rest, value = .null ∨ ∃ number, value = .integer number :=
      fun value member => cells value (List.mem_cons_of_mem _ member)
    rcases cells head (List.mem_cons_self ..) with isNull | ⟨number, isInteger⟩
    · subst isNull
      simp only [List.foldl_cons, integerCells, List.filterMap_cons] at induction ⊢
      rw [show state.add .null = state by simp [SumState.add, Value.sumInput?]]
      exact induction restCells state
    · subst isInteger
      simp only [List.foldl_cons, integerCells, List.filterMap_cons] at induction ⊢
      exact induction restCells _

/-- For every state: the value of {lit}`SUM` ({name}`SumState.sumValue`) is the {lit}`integer overflow` error exactly
when the state has an input, is approximate, and has the overflow flag. Proof sketch: unfold
{name}`SumState.sumValue`; the three tests are the three conditions. -/
theorem SumState.sumValue_isNone_iff (state : SumState) :
    state.sumValue.isNone = true ↔ state.count ≠ 0 ∧ state.approximate = true ∧ state.overflow = true := by
  unfold SumState.sumValue
  by_cases noInput : state.count = 0 <;> by_cases approximate : state.approximate = true <;>
    by_cases overflow : state.overflow = true <;> simp [noInput, approximate, overflow]

/-- The overflow of {lit}`SUM` over integers, for every values that are all NULL or integers: the value of
{lit}`SUM` is the {lit}`integer overflow` error ({name}`SumState.sumValue` is {lean}`Option.none`) exactly when some
first part of the integers, in order (NULL skipped), has an exact sum outside the 64-bit range
({name}`fitsInt64Range`). A first part is the first {lit}`k` integers for a number {lit}`k`, also the whole list. The
statement holds also when the later integers bring the sum back: {lit}`SUM` of {lit}`9223372036854775807, 1, -1` fails.
Proof sketch: {name}`foldl_add_integerCells` reduces the values to their integers, and {name}`sumFold_integers`
says that the state is approximate with the flag exactly when some first part leaves the range; the flag makes
the value an error when there is an input. -/
theorem sumOf_fails_iff (values : List Value)
    (cells : ∀ value ∈ values, value = .null ∨ ∃ number, value = .integer number) :
    (sumOf values).sumValue.isNone = true ↔
      ∃ k, fitsInt64Range (((integerCells values).take k).sum) = false := by
  unfold sumOf
  rw [foldl_add_integerCells values cells, SumState.sumValue_isNone_iff]
  obtain ⟨count, leaves, stays⟩ := sumFold_integers (integerCells values) {} rfl fitsInt64Range_zero
  simp only [Int.zero_add] at leaves stays
  change (∃ k, fitsInt64Range (((integerCells values).take k).sum) = false) → _ at leaves
  constructor
  · rintro ⟨-, approximate, -⟩
    refine Classical.byContradiction fun noLeave => ?_
    have := stays fun k => by simpa using fun leaves => noLeave ⟨k, leaves⟩
    simp_all
  · rintro ⟨k, outside⟩
    obtain ⟨approximate, overflow⟩ := leaves ⟨k, outside⟩
    refine ⟨?_, approximate, overflow⟩
    rw [count]
    intro zero
    have empty : integerCells values = [] := List.eq_nil_of_length_eq_zero (by simpa using zero)
    simp [empty] at outside
    rw [fitsInt64Range_zero] at outside
    contradiction

/-! The values and faults of {lit}`SUM` over integer and NULL inputs. These laws connect the
aggregate expression to exact integer addition and the first partial sum outside the 64-bit range. -/

/-- For every integer list and exact state, if adding each prefix of the list to the state's sum
fits in 64 bits, the fold increments the count by the list's length and adds its sum. All other
state fields stay the same. Proof sketch: induction on the list, using
{name}`SumState.add_integer_exact` for each addition. -/
theorem sumFold_exact (ints : List Int) (state : SumState) (exact : state.approximate = false)
    (fits : ∀ k, fitsInt64Range (state.integerSum + (ints.take k).sum) = true) :
    ints.foldl (fun state value => state.add (.integer value)) state =
      { state with count := state.count + ints.length, integerSum := state.integerSum + ints.sum } := by
  induction ints generalizing state with
  | nil => simp
  | cons head rest ih =>
    have first : fitsInt64Range (state.integerSum + head) = true := by simpa using fits 1
    rw [List.foldl_cons, SumState.add_integer_exact state head exact first]
    rw [ih { state with count := state.count + 1, integerSum := state.integerSum + head }
      exact (fun k => by simpa [Int.add_assoc] using fits (k + 1))]
    simp [Int.add_assoc]
    omega

/-- For every list of integer or NULL values whose integer prefixes all fit in 64 bits,
{name}`sumOf` produces NULL when there is no integer, and otherwise the exact integer sum.
Proof sketch: discard NULL with {name}`foldl_add_integerCells`, then use {name}`sumFold_exact`
from the empty state and the definition of {name}`SumState.sumValue`. -/
theorem sumOf_value_of_fits (values : List Value)
    (cells : ∀ value ∈ values, value = .null ∨ ∃ number, value = .integer number)
    (fits : ∀ k, fitsInt64Range (((integerCells values).take k).sum) = true) :
    (sumOf values).sumValue = some (if integerCells values = [] then .null else .integer (integerCells values).sum) := by
  unfold sumOf
  rw [foldl_add_integerCells values cells, sumFold_exact _ {} rfl (by simpa using fits)]
  simp [SumState.sumValue, List.length_eq_zero_iff, apply_ite]

namespace Resolved

/-- For every context, rows and operand, {lit}`SUM` evaluates the operand on each row and reads
{name}`SumState.sumValue` from those inputs. Its value is NULL when the sum reports an error;
{name}`Aggregate.fails` reports that error separately. Proof sketch: the definition computes. -/
theorem Aggregate.eval_sum (context : EvalContext) (rows : List (List Value)) (operand : Expr) :
    (Aggregate.sum operand).eval context rows =
      (sumOf (rows.map (operand.eval context))).sumValue.getD .null := by rfl

/-- For every context, rows and operand, {lit}`SUM` fails exactly when its sum has no value.
Proof sketch: the definition computes. -/
theorem Aggregate.fails_sum (context : EvalContext) (rows : List (List Value)) (operand : Expr) :
    (Aggregate.sum operand).fails context rows =
      (sumOf (rows.map (operand.eval context))).sumValue.isNone := by rfl

/-- For every context and rows, {lit}`count(*)` does not fail.
Proof sketch: the definition computes. -/
theorem Aggregate.fails_countRows (context : EvalContext) (rows : List (List Value)) :
    Aggregate.countRows.fails context rows = false := by rfl

/-! The value rules of the aggregates (ADR 0027, D1, phase {lit}`aggregate`): what
{name}`Belay.Sqlite.Model.Resolved.Aggregate.eval` gives over the rows of a group. An aggregate of an
operand that is NULL on every row, which includes a group of no row, gives NULL for {lit}`sum`,
{lit}`avg`, {lit}`min`, {lit}`max` and {lit}`group_concat`, 0 for {lit}`count` and 0.0 for
{lit}`total`. {lit}`count(x)` is {lit}`count(*)` when {lit}`x` is never NULL. {lit}`min` and
{lit}`max` give a value of the operand that no other value is less (more) than under the
collation: the modeled comparison, not a numeric order. {lit}`group_concat` without a separator
joins the texts of its values with commas. -/

/-- For every value, the value is NULL when {name}`Value.isNull` is true. Proof sketch: by cases on
the value; {name}`Value.isNull` is false for every value that is not NULL. -/
theorem Value.eq_null_of_isNull {value : Value} (null : value.isNull = true) : value = .null := by
  cases value <;> simp_all [Value.isNull]

/-- For every list of NULL values, the state of {lit}`SUM` after the list is the empty state:
{lit}`SUM` skips NULL. Proof sketch: induction; a NULL value has no sum input. -/
theorem sumOf_allNull : ∀ {values : List Value}, (∀ value ∈ values, value.isNull = true) → sumOf values = {}
  | [], _ => rfl
  | value :: rest, nulls => by
    have head := Value.eq_null_of_isNull (nulls value (List.mem_cons_self ..))
    subst head
    exact sumOf_allNull (values := rest) fun other member => nulls other (List.mem_cons_of_mem _ member)

/-- All-NULL rule: for every context, rows and operand that is NULL on every row (for example over
no row), {lit}`count(x)` is 0; {lit}`sum`, {lit}`avg`, {lit}`min`, {lit}`max` and
{lit}`group_concat` without a separator are NULL; {lit}`total` is 0.0; and {lit}`sum` does not
fail. Proof sketch: the state of {lit}`SUM` is the empty state ({name}`sumOf_allNull`), the
extremum and the text of no value that is not NULL are NULL, and no row is counted. -/
theorem Aggregate.eval_allNull (context : EvalContext) (rows : List (List Value)) (operand : Expr)
    (collation : Collation) (nulls : ∀ row ∈ rows, (operand.eval context row).isNull = true) :
    (Aggregate.count operand).eval context rows = .integer 0 ∧
      (Aggregate.sum operand).eval context rows = .null ∧ (Aggregate.sum operand).fails context rows = false ∧
      (Aggregate.avg operand).eval context rows = .null ∧
      (Aggregate.total operand).eval context rows = realValue (Float.ofInt 0) ∧
      (Aggregate.min operand collation).eval context rows = .null ∧
      (Aggregate.max operand collation).eval context rows = .null ∧
      (Aggregate.groupConcat operand none).eval context rows = .null := by
  have values : ∀ value ∈ rows.map (operand.eval context), value.isNull = true := by
    simpa using nulls
  have noValue : (rows.map (operand.eval context)).filter (!·.isNull) = [] :=
    List.filter_eq_nil_iff.mpr fun value member => by simp [values value member]
  have concat : ∀ (text : Option (List UInt8)) (items : List (List Value)), (∀ row ∈ items,
      (operand.eval context row).isNull = true) →
      concatRows text (items.map fun row => (operand.eval context row, none)) = text := by
    intro text items
    induction items with
    | nil => intro _; rfl
    | cons row rest ih =>
      intro allNull
      simp only [List.map_cons, concatRows, allNull row (List.mem_cons_self ..), ite_true]
      exact ih fun other member => allNull other (List.mem_cons_of_mem _ member)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Aggregate.eval] using nulls
  · simp [Aggregate.eval, sumOf_allNull values, SumState.sumValue]
  · simp [Aggregate.fails, sumOf_allNull values, SumState.sumValue]
  · simp [Aggregate.eval, sumOf_allNull values, SumState.averageValue]
  · simp [Aggregate.eval, sumOf_allNull values, SumState.totalValue]
  · simp [Aggregate.eval, extremum, noValue]
  · simp [Aggregate.eval, extremum, noValue]
  · simp [Aggregate.eval, groupConcatValue, concat none rows nulls]

/-- One step of the extremum fold keeps its invariant: for every comparison that is a total order,
value that is not NULL, previous best and seen values, if the best is NULL with nothing seen, or a
seen value that is not NULL and at most every seen value, then after the step the same holds with
the value seen too. Proof sketch: by cases on the invariant and on the comparison of the value
with the best; the order is transitive, and its opposite is the swapped comparison. -/
theorem extremum_step {cmp : Value → Value → Ordering} [Std.TransCmp cmp] {value best : Value}
    {seen : List Value} (present : value.isNull = false)
    (invariant : (best.isNull = true ∧ seen = []) ∨ (best ∈ seen ∧ best.isNull = false ∧ ∀ u ∈ seen, (cmp best u).isLE)) :
    let next := if best.isNull || (cmp value best == .lt) then value else best
    next ∈ seen ++ [value] ∧ next.isNull = false ∧ ∀ u ∈ seen ++ [value], (cmp next u).isLE := by
  intro next
  rcases invariant with ⟨null, rfl⟩ | ⟨member, notNull, least⟩
  · have chosen : next = value := by simp [next, null]
    rw [chosen]
    refine ⟨by simp, present, fun u inU => ?_⟩
    have single : u = value := by simpa using inU
    rw [single]
    exact Std.ReflCmp.isLE_rfl
  · by_cases less : cmp value best = .lt
    · have chosen : next = value := by simp [next, less]
      rw [chosen]
      refine ⟨by simp, present, fun u inU => ?_⟩
      rcases List.mem_append.mp inU with old | new
      · exact Std.TransCmp.isLE_trans (by simp [less]) (least u old)
      · rw [List.mem_singleton.mp new]
        exact Std.ReflCmp.isLE_rfl
    · have chosen : next = best := by simp [next, notNull, less]
      rw [chosen]
      refine ⟨List.mem_append_left _ member, notNull, fun u inU => ?_⟩
      rcases List.mem_append.mp inU with old | new
      · exact least u old
      · rw [List.mem_singleton.mp new, Std.OrientedCmp.eq_swap (cmp := cmp) (a := best) (b := value)]
        cases order : cmp value best <;> simp [order, Ordering.swap] at less ⊢

/-- Extremum rule: for every comparison that is a total order and values, the extremum of the
values that are less ({name}`extremum` with the test {lit}`cmp a b == .lt`) is NULL exactly when
every value is NULL; otherwise it is one of the values, it is not NULL, and it is at most every value
that is not NULL. Proof sketch: induction on the values that are not NULL, with the invariant of
{name}`extremum_step`. -/
theorem extremum_spec {cmp : Value → Value → Ordering} [Std.TransCmp cmp] (values : List Value) :
    ((extremum (fun a b => cmp a b == .lt) values).isNull = true ↔ ∀ value ∈ values, value.isNull = true) ∧
      ((extremum (fun a b => cmp a b == .lt) values).isNull = false →
        extremum (fun a b => cmp a b == .lt) values ∈ values ∧
          ∀ value ∈ values, value.isNull = false → (cmp (extremum (fun a b => cmp a b == .lt) values) value).isLE) := by
  have fold : ∀ (items seen : List Value) (best : Value), (∀ v ∈ items, v.isNull = false) →
      ((best.isNull = true ∧ seen = []) ∨ (best ∈ seen ∧ best.isNull = false ∧ ∀ u ∈ seen, (cmp best u).isLE)) →
      let result := items.foldl (fun best value => if best.isNull || (cmp value best == .lt) then value else best) best
      (result.isNull = true ∧ seen ++ items = []) ∨
        (result ∈ seen ++ items ∧ result.isNull = false ∧ ∀ u ∈ seen ++ items, (cmp result u).isLE) := by
    intro items
    induction items with
    | nil => intro seen best _ invariant; simpa using invariant
    | cons value rest ih =>
      intro seen best present invariant
      have step := extremum_step (cmp := cmp) (present value (List.mem_cons_self ..)) invariant
      simpa using ih (seen ++ [value]) _ (fun v member => present v (List.mem_cons_of_mem _ member))
        (.inr step)
  have result := fold (values.filter (!·.isNull)) [] .null (by simp) (.inl ⟨rfl, rfl⟩)
  simp only [List.nil_append] at result
  have same : extremum (fun a b => cmp a b == .lt) values = (values.filter (!·.isNull)).foldl
      (fun best value => if best.isNull || (cmp value best == .lt) then value else best) .null := rfl
  rw [same]
  revert result
  generalize (values.filter (!·.isNull)).foldl
    (fun best value => if best.isNull || (cmp value best == .lt) then value else best) Value.null = best
  rintro (⟨null, empty⟩ | ⟨member, notNull, least⟩)
  · rw [List.filter_eq_nil_iff] at empty
    exact ⟨⟨fun _ value inValues => by simpa using empty value inValues, fun _ => null⟩, by simp [null]⟩
  · refine ⟨⟨by simp [notNull], fun allNull => ?_⟩, fun _ => ⟨(List.mem_filter.mp member).1, fun value inValues
      present => least value (List.mem_filter.mpr ⟨inValues, by simp [present]⟩)⟩⟩
    obtain ⟨inValues, keep⟩ := List.mem_filter.mp member
    simp [allNull _ inValues] at keep

/-- {lit}`group_concat` rule: for every context, operand and group of a first row and later rows on
which the operand is not NULL, {lit}`group_concat` without a separator is the TEXT of the first row's
value ({name}`concatText`) followed, for each later row in order, by a comma (byte 44) and the row's
value. For example the values {lit}`'a'` and {lit}`'b'` give {lit}`'a,b'`. Proof sketch: induction on
the later rows with the text so far; each row that is not NULL adds the comma and its text. -/
theorem Aggregate.eval_groupConcat_of_notNull (context : EvalContext) (operand : Expr) (first : List Value)
    (rest : List (List Value)) (present : ∀ row ∈ first :: rest, (operand.eval context row).isNull = false) :
    (Aggregate.groupConcat operand none).eval context (first :: rest) =
      .text (concatText (operand.eval context first) ++
        (rest.map fun row => 44 :: concatText (operand.eval context row)).flatten) := by
  have joined : ∀ (text : List UInt8) (items : List (List Value)),
      (∀ row ∈ items, (operand.eval context row).isNull = false) →
      concatRows (some text) (items.map fun row => (operand.eval context row, none)) =
        some (text ++ (items.map fun row => 44 :: concatText (operand.eval context row)).flatten) := by
    intro text items
    induction items generalizing text with
    | nil => intro _; simp [concatRows]
    | cons row later ih =>
      intro notNull
      simp only [List.map_cons, concatRows, notNull row (List.mem_cons_self ..), Bool.false_eq_true, ite_false]
      rw [ih _ fun other member => notNull other (List.mem_cons_of_mem _ member)]
      simp [concatSeparator]
  simp only [Aggregate.eval, CallChoice.arrange_default, List.map_cons, groupConcatValue,
    concatRows, Option.map_none,
    present first (List.mem_cons_self ..), Bool.false_eq_true, ite_false]
  rw [joined _ rest fun row member => present row (List.mem_cons_of_mem _ member)]

/-- For each text and list of rows: {name}`concatRows` gives the same text over the rows whose
operand is not NULL as over all rows, because it skips a NULL operand and its separator. Proof
sketch: induction on the rows; a NULL operand is skipped on both sides. -/
theorem concatRows_filter : ∀ (text : Option (List UInt8)) (rows : List (Value × Option Value)),
    concatRows text (rows.filter fun row => !row.1.isNull) = concatRows text rows
  | _, [] => rfl
  | text, (value, separator) :: rest => by
    cases null : value.isNull <;> simp [concatRows, null, concatRows_filter]

end Resolved

end Belay.Sqlite.Model
