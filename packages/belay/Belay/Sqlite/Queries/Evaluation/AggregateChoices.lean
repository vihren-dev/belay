import Belay.Sqlite.Model

set_option doc.verso true

/-! Aggregate values for each valid choice of input order and extremum member. Use the fixed
values for empty groups, NULL operands, integer sums and comparisons that separate input values. -/

namespace Belay.Sqlite
open Model Model.Resolved

/-- For every valid choice, COUNT of an expression counts the non-NULL inputs in the group. Proof
sketch: filtering the chosen permutation preserves the number of retained rows. -/
theorem count_of_valid {context : EvalContext} {group : List ResultRow}
    {call : Aggregate} {choice : CallChoice}
    (valid : choice.Valid context group call) (operand : Expr) :
    (Aggregate.count operand).eval context group choice =
      .integer (group.filter fun row => !(operand.eval context row).isNull).length :=
  congrArg (fun n : Nat => Value.integer n)
    (((CallChoice.arrange_perm ((CallChoice.valid_iff ..).mpr valid)).filter
      _).length_eq)

/-- For every list of NULL values, the exact overflow test of {lit}`SUM` ({name}`sumOrderTest`)
gives {name}`RangeExit.never`: no arrangement of the values overflows. Proof sketch: each NULL
value is of the integer class with the weight 0, so each sum of the weights is 0. -/
theorem sumOrderTest_of_nulls {values : List Value}
    (nulls : ∀ value ∈ values, value.isNull = true) : sumOrderTest values = some .never := by
  rw [List.eq_replicate_iff.mpr ⟨rfl, fun value member => Resolved.Value.eq_null_of_isNull
    (nulls value member)⟩]
  generalize values.length = count
  simp [sumOrderTest, rangeExit, positivePart, negativePart, Value.sumIntegerClass,
    Value.sumWeight, Value.sumInput?, fitsInt64Range, int64Minimum,
    int64Maximum]

/-- On integer and NULL inputs, every arrangement has the exact sum when no order overflows. An
empty list of integer inputs gives NULL. Proof sketch: {name}`sumOf_perm_of_never` restores the
original order. The absence of overflow in that order bounds each prefix sum. -/
theorem sum_value_of_never {α : Type} (input : α → Value) {rows arranged : List α}
    (perm : arranged.Perm rows)
    (cells : ∀ value ∈ rows.map input, value = .null ∨ ∃ n, value = .integer n)
    (never : sumOrderTest (rows.map input) = some .never) :
    (sumOf (arranged.map input)).sumValue = some
      (if integerCells (rows.map input) = [] then .null else .integer (integerCells
        (rows.map input)).sum) := by
  have classes : (rows.map input).all Value.sumIntegerClass = true := by
    refine List.all_eq_true.mpr fun value member => ?_
    rcases cells value member with rfl | ⟨_, rfl⟩ <;> rfl
  rw [sumOf_perm_of_never input rows classes never arranged perm]
  apply sumOf_value_of_fits _ cells
  intro k
  apply Bool.ne_false_iff.mp
  exact fun outside => sumOrderTest_describes input rows .never never rows (.refl rows)
    ((sumOf_fails_iff _ cells).mpr ⟨k, outside⟩)

variable {context : EvalContext} {rows : List ResultRow}
variable {operand : Expr} {collation : Collation} {choice : CallChoice}

/-- Each valid choice for MIN gives a member of the extremum class of the inputs. This includes
NULL when all inputs are NULL. Proof sketch: an explicit member passes the comparison test.
Otherwise the extremum comes from a permutation of the group. -/
theorem min_class
    (valid : choice.Valid context rows (.min operand collation)) :
    inExtremumClass collation.compare (rows.map (operand.eval context))
      ((Aggregate.min operand collation).eval context rows choice) = true := by
  cases h : choice.member with
  | none =>
    simpa [Aggregate.eval, CallChoice.pick, h] using
      extremum_perm_inExtremumClass collation.compare
        ((CallChoice.arrange_perm ((CallChoice.valid_iff ..).mpr valid)).map (operand.eval context))
  | some value =>
    have member := (Aggregate.extremumMember_iff ..).mpr (valid.2 value h)
    rw [extremumMember_min] at member
    simpa [Aggregate.eval, CallChoice.pick, h] using (memberCheck_iff ..).1 member

/-- Each valid choice for MAX gives a member of the extremum class under the reverse comparison.
Proof sketch: reverse the comparison in the membership test and the extremum of the arrangement.
-/
theorem max_class
    (valid : choice.Valid context rows (.max operand collation)) :
    inExtremumClass (fun a b => collation.compare b a) (rows.map (operand.eval context))
      ((Aggregate.max operand collation).eval context rows choice) = true := by
  cases h : choice.member with
  | none =>
    simpa [Aggregate.eval, CallChoice.pick, h, opposite_lt_eq_gt] using
      extremum_perm_inExtremumClass (fun a b => collation.compare b a)
        ((CallChoice.arrange_perm ((CallChoice.valid_iff ..).mpr valid)).map (operand.eval context))
  | some value =>
    have member := (Aggregate.extremumMember_iff ..).mpr (valid.2 value h)
    rw [extremumMember_max] at member
    simpa [Aggregate.eval, CallChoice.pick, h] using (memberCheck_iff ..).1 member

/-- For any transitive comparison, two members of an extremum class are equal if equal comparisons
between non-NULL input values imply value equality. This applies to {name}`min_class` and
{name}`max_class`, including empty groups. Proof sketch: a NULL member requires all inputs to be
NULL. Otherwise both members compare equal to the extremum. -/
theorem unique_extremum {cmp : Value → Value → Ordering} [Std.TransCmp cmp] {values : List Value}
    (separates : ∀ a ∈ values, a.isNull = false → ∀ b ∈ values, b.isNull = false →
      cmp a b = .eq → a = b) {a b : Value}
    (left : inExtremumClass cmp values a = true) (right : inExtremumClass cmp values b = true) :
    a = b := by
  rw [inExtremumClass_iff_compare] at left right
  rcases left with ⟨rfl, nulls⟩ | ⟨ma, na, ea⟩ <;>
    rcases right with ⟨rfl, allNull⟩ | ⟨mb, nb, eb⟩
  · rfl
  · simp [nulls b mb] at nb
  · simp [allNull a ma] at na
  · exact separates a ma na b mb nb (Std.TransCmp.eq_trans ea (Std.OrientedCmp.eq_comm.mp eb))

variable (separates : ∀ a ∈ rows.map (operand.eval context), a.isNull = false →
  ∀ b ∈ rows.map (operand.eval context), b.isNull = false → collation.compare a b = .eq → a = b)
include separates

/-- If equal comparisons between non-NULL input values imply value equality, every valid MIN
choice has the default MIN value. Proof sketch: {name}`unique_extremum` identifies the members
given by {name}`min_class` for the chosen and default evaluations. -/
theorem min_eq_of_separates (valid : choice.Valid context rows (.min operand collation)) :
    (Aggregate.min operand collation).eval context rows choice =
      (Aggregate.min operand collation).eval context rows :=
  unique_extremum separates (min_class valid) (extremum_inExtremumClass ..)

/-- If equal comparisons between non-NULL inputs imply value equality, every valid MAX choice has
the default MAX value. Proof sketch: apply {name}`unique_extremum` under the reverse comparison,
using {name}`max_class` for both choices. -/
theorem max_eq_of_separates (valid : choice.Valid context rows (.max operand collation)) :
    (Aggregate.max operand collation).eval context rows choice =
      (Aggregate.max operand collation).eval context rows :=
  unique_extremum (fun a ha na b hb nb eq => (separates b hb nb a ha na eq).symm)
    (max_class valid) (max_class (choice := {}) ⟨by simp, by simp⟩)

omit separates

/-- On an empty group, any valid choice gives the default value of its call. Proof sketch: no
member or nonempty arrangement is valid. -/
theorem eval_empty_choice {context : EvalContext} {call : Aggregate} {choice : CallChoice}
    (valid : choice.Valid context [] call) :
    call.eval context [] choice = call.eval context [] := by
  have noMember : choice.member = none := by
    cases member : choice.member with
    | none => rfl
    | some value =>
      obtain ⟨_, _, _, _, _, found⟩ := valid.2 value member
      simp at found
  have empty := List.perm_nil.mp (CallChoice.arrange_perm ((CallChoice.valid_iff ..).mpr valid))
  cases call <;> simp [Aggregate.eval, CallChoice.pick, noMember, empty]

/-- If every value in a concatenation is NULL, every separator is skipped and the accumulator
keeps its value. Proof sketch: each row enters the NULL branch of {name}`concatRows`. -/
theorem concatRows_of_nulls {items : List (Value × Option Value)}
    (nulls : ∀ item ∈ items, item.1.isNull = true) (text : Option (List UInt8)) :
    concatRows text items = text := by
  induction items with
  | nil => rfl
  | cons head rest ih =>
    simp [concatRows, nulls head List.mem_cons_self, ih (fun x h => nulls x (.tail _ h))]

/-- For any valid choice, COUNT of rows gives the size of the group. When the operand is NULL on
every row, COUNT of the operand gives zero, TOTAL gives real zero, and SUM, AVG, MIN, MAX and
{lit}`GROUP_CONCAT` give NULL. The separator can vary on every row. JSON calls have no condition.
Proof sketch: transfer NULL values to the chosen arrangement and use
{name}`Aggregate.eval_allNull`. A valid extremum choice has no explicit member. -/
theorem eval_null_choice {context : EvalContext} {rows : List ResultRow}
    {call : Aggregate} {choice : CallChoice} (valid : choice.Valid context rows call) :
    let nulls := fun (e : Expr) => ∀ row ∈ rows, (e.eval context row).isNull = true
    let value := call.eval context rows choice
    match call with
    | .countRows => value = .integer rows.length
    | .count e => nulls e → value = .integer 0
    | .total e => nulls e → value = realValue (Float.ofInt 0)
    | .sum e | .avg e | .min e _ | .max e _ | .groupConcat e _ => nulls e → value = .null
    | .jsonGroupArray .. | .jsonGroupObject .. => True := by
  have perm := CallChoice.arrange_perm ((CallChoice.valid_iff ..).mpr valid)
  have read (e : Expr) (c : Collation) (h : ∀ row ∈ rows, (e.eval context row).isNull = true) :=
    Aggregate.eval_allNull context (choice.arrange rows) e c (fun row m => h row (perm.subset m))
  dsimp only
  cases call with
  | countRows => exact congrArg (fun n : Nat => Value.integer n) perm.length_eq
  | count e => exact fun h => (read e .binary h).1
  | total e => exact fun h => (read e .binary h).2.2.2.2.1
  | sum e => exact fun h => (read e .binary h).2.1
  | avg e => exact fun h => (read e .binary h).2.2.2.1
  | min e c | max e c =>
    intro h
    first | have member := min_class valid | have member := max_class valid
    rcases (inExtremumClass_iff ..).mp member with ⟨equal, _⟩ | ⟨inside, present, _⟩
    · exact equal
    · obtain ⟨row, found, equal⟩ := List.mem_map.mp (Bags.Bag.mem_ofList.mp inside)
      exact absurd (equal ▸ h row found) (by simp [present])
  | groupConcat e sep =>
    intro h
    simp only [Aggregate.eval, groupConcatValue]
    rw [concatRows_of_nulls (by simpa using fun row m => h row (perm.subset m))]
  | jsonGroupArray | jsonGroupObject => trivial

end Belay.Sqlite
