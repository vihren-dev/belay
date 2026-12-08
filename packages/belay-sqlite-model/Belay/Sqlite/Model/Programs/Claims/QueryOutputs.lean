import Belay.Sqlite.Model.Programs.Scripts.Output
import Belay.Sqlite.Model.Bags.ForallArrange

set_option doc.verso true

/-! What the output of a query says about its rows, for every result that SQLite may give: which
statements only read, and whether an output has rows or has none. The surface states queries as
propositions with them ({lit}`Holds`, {lit}`Empty` and {lit}`Fails`). -/

namespace Belay.Sqlite.Model

/-- {lit}`output.returnsResult permits Q` tests the property of the ranked results. At a
permitted output, the sample and every result admitted by {lit}`permits` must satisfy {lit}`Q`.

* {name}`Output.rows` with the ranked rows {lit}`result`: {lit}`Q result`;
* {name}`Output.oneOf` with the results {lit}`results`: the list is not empty and each result
  in it satisfies {lit}`Q`;
* {name}`Output.permitted`: the sample and each result that the predicate permits satisfy the
  property;
* {name}`Output.done`, {name}`Output.error` and {name}`Output.unmodeled`: false.

The property reads a ranked result ({name}`Bags.Ranked`): its tie groups, the bag of all its rows
({name}`Bags.Ranked.toBag`), or the lists that it permits ({name}`Bags.Ranked.arrange`). An empty
choice is false, not true without a check. For example, {lean}`Output.bag [[.integer 1]]`
returns a result with one row, and {lean}`Output.error 1` returns no result. Use
{lit}`fun _ => True` when only success matters. -/
def Output.returnsResult (permits property : Bags.Ranked (List Value) → Prop) : Output → Prop
  | .rows found => property found
  | .oneOf results => results ≠ [] ∧ ∀ result ∈ results, property result
  | .permitted sample => property sample ∧ ∀ result, permits result → property result
  | .done _ | .error _ | .unmodeled _ => False

/-- If the predicate admits the sample, a permitted output satisfies {name}`Output.returnsResult`
exactly when each admitted result satisfies the property. Proof sketch: specialize the universal
claim to the sample. -/
theorem Output.returnsResult_permitted_iff {permits property : Bags.Ranked (List Value) → Prop}
    {sample : Bags.Ranked (List Value)} (admitted : permits sample) :
    (Output.permitted sample).returnsResult permits property ↔
      ∀ result, permits result → property result :=
  ⟨And.right, fun each => ⟨each sample admitted, each⟩⟩

/-- {name}`Output.returnsResult` is decidable for each output when its property is decidable: the
check decides the property of the ranked rows, or of each result of a choice. So {lit}`decide`
proves a claim on listed outputs. The permitted case uses classical decision. -/
noncomputable instance (permits property : Bags.Ranked (List Value) → Prop)
    [DecidablePred property] (output : Output) :
    Decidable (output.returnsResult permits property) :=
  match output with
  | .rows found => inferInstanceAs (Decidable (property found))
  | .oneOf results => inferInstanceAs (Decidable (results ≠ [] ∧ ∀ result ∈ results, property result))
  | .permitted _ => Classical.propDecidable _
  | .done _ | .error _ | .unmodeled _ => isFalse id

/-- {lit}`output.returnsError E`: the output is an error ({name}`Output.error`) whose result code
satisfies {lit}`E`. Every other output is false. Use {lit}`fun _ => True` for any error. -/
def Output.returnsError (property : Nat → Prop) : Output → Prop
  | .error code => property code
  | .rows _ | .oneOf _ | .done _ | .unmodeled _ | .permitted _ => False

/-- {name}`Output.returnsError` is decidable for each output when its property is decidable: the
check decides the property of the result code of an error. -/
instance (property : Nat → Prop) [DecidablePred property] (output : Output) :
    Decidable (output.returnsError property) :=
  match output with
  | .error code => inferInstanceAs (Decidable (property code))
  | .rows _ | .oneOf _ | .done _ | .unmodeled _ | .permitted _ => isFalse id

/-- Decide {name}`Output.returnsResult` for the property “has at least one row”.

* For {name}`Output.rows`, the result must have at least one row.
* For {name}`Output.oneOf`, the list must be nonempty and each result must have at least one row.
* For {name}`Output.permitted`, the sample and each admitted result must have at least one row.
* A completion, an error and an unmodeled output give false. -/
noncomputable def Output.hasRows (permits : Bags.Ranked (List Value) → Prop)
    (output : Output) : Bool :=
  decide (output.returnsResult permits (·.toBag.card ≠ 0))

/-- Decide {name}`Output.returnsResult` for the property “has zero rows”.

* For {name}`Output.rows`, the result must have zero rows.
* For {name}`Output.oneOf`, the list must be nonempty and each result must have zero rows.
* For {name}`Output.permitted`, the sample and each admitted result must have zero rows.
* A completion, an error and an unmodeled output give false. -/
noncomputable def Output.hasNoRows (permits : Bags.Ranked (List Value) → Prop)
    (output : Output) : Bool :=
  decide (output.returnsResult permits (·.toBag.card = 0))

/-- For every output and statement predicate, {name}`Output.hasRows` is true exactly when
{name}`Output.returnsResult` holds with that predicate for a nonzero row count.
Proof sketch: unfold the decision. -/
theorem Output.hasRows_iff_returnsResult (output : Output)
    (permits : Bags.Ranked (List Value) → Prop) :
    output.hasRows permits = true ↔ output.returnsResult permits (·.toBag.card ≠ 0) := by
  simp [Output.hasRows]

/-- For every output and statement predicate, {name}`Output.hasNoRows` is true exactly when
{name}`Output.returnsResult` holds with that predicate for a zero row count.
Proof sketch: unfold the decision. -/
theorem Output.hasNoRows_iff_returnsResult (output : Output)
    (permits : Bags.Ranked (List Value) → Prop) :
    output.hasNoRows permits = true ↔ output.returnsResult permits (·.toBag.card = 0) := by
  simp [Output.hasNoRows]

/-- For every predicate, an output that has rows cannot also have no rows. Proof sketch: use the
sample for a permitted output and the first result for a listed choice. -/
theorem Output.hasRows_not_hasNoRows (output : Output) (permits : Bags.Ranked (List Value) → Prop)
    (rows : output.hasRows permits = true) :
    output.hasNoRows permits = false := by
  apply Bool.eq_false_iff.mpr
  intro empty
  rw [Output.hasNoRows_iff_returnsResult] at empty
  rw [Output.hasRows_iff_returnsResult] at rows
  cases output with
  | rows _ => exact rows empty
  | oneOf results =>
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil results rows.1
    exact rows.2 r hr (empty.2 r hr)
  | permitted r => exact rows.1 empty.1
  | done _ | error _ | unmodeled _ => exact rows.elim

/-- An output with rows is no error. Proof sketch: inspect the output. -/
theorem Output.hasRows_not_isError (output : Output) (permits : Bags.Ranked (List Value) → Prop)
    (rows : output.hasRows permits = true) : output.isError = false := by
  cases output <;> simp_all [Output.hasRows_iff_returnsResult, Output.returnsResult, Output.isError]

/-- An output with no rows is no error. Proof sketch: inspect the output. -/
theorem Output.hasNoRows_not_isError (output : Output) (permits : Bags.Ranked (List Value) → Prop)
    (empty : output.hasNoRows permits = true) : output.isError = false := by
  cases output <;>
    simp_all [Output.hasNoRows_iff_returnsResult, Output.returnsResult, Output.isError]

/-- {lit}`output.returnsBag permits rows` uses {name}`Output.returnsResult` to require that
the bag of each result ({name}`Bags.Ranked.toBag`) equals the bag of {lit}`rows`. At
{name}`Output.permitted`, the property must hold for the sample and every result admitted by
{lit}`permits`. For example, {lean}`Output.bag [[.integer 2], [.integer 1]]` returns the bag
of {lit}`[[.integer 1], [.integer 2]]`. -/
def Output.returnsBag (permits : Bags.Ranked (List Value) → Prop)
    (rows : List (List Value)) (output : Output) : Prop :=
  output.returnsResult permits fun result => result.toBag = Bags.Bag.ofList rows

/-- On listed outputs, the kernel checks {name}`Output.returnsBag` by comparing the bags with
{name}`Resolved.rowBagDecEq`. A permitted output uses classical decision. -/
noncomputable instance (permits : Bags.Ranked (List Value) → Prop) (rows : List (List Value))
    (output : Output) : Decidable (output.returnsBag permits rows) :=
  inferInstanceAs (Decidable (output.returnsResult permits _))

/-- {lit}`output.returnsLists permits Q` uses {name}`Output.returnsResult` to require that
each list of rows permitted by each ranked result ({name}`Bags.Ranked.arrange`) satisfies
{lit}`Q`. At {name}`Output.permitted`, apply
this test to the sample and each ranked result admitted by {lit}`permits`. This is the claim of
an application that reads the rows in the order that SQLite gives them. For example,
an {lit}`ORDER BY` that separates all rows permits one list. Two different rows without
{lit}`ORDER BY` permit both orders. On listed outputs with decidable {lit}`Q`, the
decision checks each order of each group ({name}`Bags.Ranked.decidableForallArrange`), so
{lit}`decide` suits it only for small groups. Use {name}`Output.returnsBag` or
{name}`Output.returnsResult` when the claim does not depend on the order. -/
abbrev Output.returnsLists (permits : Bags.Ranked (List Value) → Prop)
    (property : List (List Value) → Prop) (output : Output) : Prop :=
  output.returnsResult permits fun result => ∀ rows, result.arrange rows → property rows

/-- For each output: {name}`Output.isError` is true exactly when the output returns an error with
any code ({name}`Output.returnsError`). Proof sketch: by cases on the output. -/
theorem Output.isError_iff_returnsError (output : Output) :
    output.isError = true ↔ output.returnsError fun _ => True := by
  cases output <;> simp [Output.isError, Output.returnsError]

end Belay.Sqlite.Model
