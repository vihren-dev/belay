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

/-! Read the choices of a valid group certificate and the output records of an aggregate block.
These laws connect a grouped result to its retained rows and an aggregate column to its value. -/

namespace Belay.Sqlite
open Model Model.Resolved

/-- For every context, query, group, choices that are valid for the group
({name}`GroupCertificate.Valid`), position of a result column and aggregate call of the column:
the choice of the column ({name}`GroupCertificate.columnCall`) is valid for the call over the
group. Proof sketch: the default choice is valid; an entry of valid choices is valid for the call
of its column. -/
theorem columnCall_valid {context : EvalContext} {query : Query}
    {group : List ResultRow} {choice : GroupCertificate}
    (valid : choice.Valid context query group) {index : Nat} {call : Aggregate}
    (column : query.columns[index]? = some (.aggregate call)) :
    (choice.columnCall index).Valid context group call := by
  unfold GroupCertificate.columnCall
  cases found : choice.columns.lookup index with
  | none => exact ⟨by simp, by simp⟩
  | some chosen =>
    obtain ⟨other, atIndex, chosenValid⟩ := valid.2.1 _ (mem_of_lookup_eq_some found)
    rw [column] at atIndex
    cases atIndex
    exact chosenValid

/-- If every result column is an aggregate call and all valid choices for each call give its
specified value, the record contains those values in column order. The order keys can use other
expressions. Proof sketch: each column gets a valid choice by {name}`columnCall_valid`. Apply the
hypothesis to each indexed call. -/
theorem aggregate_record {context : EvalContext} {query : Query}
    {group : List ResultRow} {choice : GroupCertificate}
    (valid : choice.Valid context query group) (calls : List Aggregate)
    (columns : query.columns = calls.map .aggregate) (value : Aggregate → Value)
    (fixed : ∀ call ∈ calls, ∀ c : CallChoice, c.Valid context group call →
      call.eval context group c = value call) :
    (query.groupRecord context group choice).1 = calls.map value := by
  simp only [Query.groupRecord, columns, List.zipIdx_map, List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 calls, List.map_map]
  apply List.map_congr_left
  rintro ⟨call, i⟩ member
  exact fixed call (List.fst_mem_of_mem_zipIdx member) _ (columnCall_valid valid (index := i)
    (by rw [columns, List.getElem?_map, List.mk_mem_zipIdx_iff_getElem?.mp member]; rfl))

/-- COUNT of all rows gives the size of the original group whenever the choice arranges those rows
in a permutation. Proof sketch: permutations preserve length. -/
theorem countRows_of_perm {context : EvalContext} {group : List ResultRow}
    {choice : CallChoice} (perm : (choice.arrange group).Perm group) :
    Aggregate.countRows.eval context group choice = .integer group.length :=
  congrArg (fun n : Nat => Value.integer n) perm.length_eq

section
variable {context : EvalContext} {query : Query} {rows : List ResultRow}
variable {certificate : BlockCertificate} (valid : certificate.Valid context query rows)
variable (group : List ResultRow)
include valid group

/-- For every context, query, rows, certificate that is valid for the query over the rows
({name}`BlockCertificate.Valid`) and group: the choices of the certificate for the group
({name}`BlockCertificate.group`) are valid for the group. Proof sketch:
{name}`BlockCertificate.group_valid`. -/
theorem groupChoice_valid :
    (certificate.group group).Valid context query group :=
  (GroupCertificate.valid_iff ..).mp (BlockCertificate.group_valid
    (fun entry found => (GroupCertificate.valid_iff ..).mpr (valid.1 entry found).2.2.2)
    group)

/-- For every context, query, rows and valid certificate, group, position of a result column and
row of the group: the row that the choices of the certificate for the group give to the column
({name}`GroupCertificate.columnRow`) is a row of the group. Proof sketch: without an entry the row
is the given one; an entry of a valid choice is a row of the group. -/
theorem columnRow_mem (index : Nat)
    {row : ResultRow} (member : row ∈ group) :
    (certificate.group group).columnRow index row ∈ group := by
  unfold GroupCertificate.columnRow
  cases found : (certificate.group group).columnRows.lookup index with
  | none => simpa using member
  | some chosen =>
    exact ((groupChoice_valid valid group).2.2.1 _ (mem_of_lookup_eq_some found)).2

/-- For every context, query, rows and valid certificate, group and row of the group: the row that
the choices of the certificate for the group give to {lit}`HAVING`
({name}`GroupCertificate.havingRowOr`) is a row of the group. Proof sketch: as
{name}`columnRow_mem`. -/
theorem havingRow_mem
    {row : ResultRow} (member : row ∈ group) :
    (certificate.group group).havingRowOr row ∈ group := by
  unfold GroupCertificate.havingRowOr
  cases found : (certificate.group group).havingRow with
  | none => simpa using member
  | some chosen => exact ((groupChoice_valid valid group).2.2.2.1 chosen (by simp [found])).2

end

/-- In any context, consider an aggregate block without DISTINCT, compound, filter or window cut.
For every arrangement of every ranked result in the meaning, some valid certificate gives a
permutation of the rows of the groups that HAVING keeps. Each group reads its certificate choices.
Proof sketch: project the sorted permutation of {name}`Query.exists_sorted_perm_of_meaningOn` onto
its output rows. Expand the grouped records in the permutation. -/
theorem groupedLists_of_meaning {context : EvalContext} {query window : Query}
    (aggregate : query.aggregate = true) (noFilter : query.filter = none)
    (noDistinct : query.distinct = none) (single : query.compound = none)
    (found : query.bindWindow context.parameters = some window) (offset : window.offset = 0)
    (limit : window.limit = none) {rows L : List ResultRow} {result : Bags.Ranked ResultRow}
    (permitted : query.meaningOn context (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      L.Perm ((queryGroups context query rows).filterMap fun group =>
        if query.keepsGroup context group (certificate.group group) then
          some (query.groupRecord context group (certificate.group group)).1 else none) := by
  obtain ⟨certificate, valid, ordered, perm, -, rfl⟩ :=
    Query.exists_sorted_perm_of_meaningOn single found offset limit permitted arranged
  simp only [Query.uniqueRecords, single, noDistinct, records, aggregate,
    ite_true, filtered_of_filter_none _ noFilter] at perm
  refine ⟨certificate, valid, (perm.map Prod.fst).trans (.of_eq ?_)⟩
  rw [List.map_filterMap]
  congr 1
  funext group
  split <;> rfl

end Belay.Sqlite
