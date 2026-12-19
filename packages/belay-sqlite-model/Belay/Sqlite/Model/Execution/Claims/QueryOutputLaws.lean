module

public import Belay.Sqlite.Model.Bags.Exec
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import all Belay.Sqlite.Model.Execution.State.Output

public section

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
  | .done _ | .error _ | .unmodeled _ => isFalse (by exact id)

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
  | .rows _ | .oneOf _ | .done _ | .unmodeled _ | .permitted _ => isFalse (by exact id)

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
  by exact inferInstanceAs (Decidable (output.returnsResult permits (fun result => result.toBag = Bags.Bag.ofList rows)))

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

/-! These laws characterize outputs built from lists of ranked query results. -/

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every list of results, some list {lit}`listed` has these two properties:

* its members are exactly the canonical forms of the results of the list
  ({name}`Bags.Ranked.canon`);
* {name}`Output.ofResults` gives {name}`Output.rows` of its result when it has one result,
  {name}`Output.oneOf` of it when it has two or more, and {name}`Output.unmodeled` when it has
  none.

The formula does not say that {lit}`listed` is sorted or has each result once. The witness is
{name}`Output.listedResults`, which removes repeats and sorts the results. Proof sketch: sorting
and removing repeats keep the members ({name}`Bags.stableSort_perm`, {name}`List.mem_eraseDups`). -/
theorem Output.ofResults_listed (rs : List (Bags.Ranked (List Value))) :
    ∃ listed : List (Bags.Ranked (List Value)), (∀ x, x ∈ listed ↔ ∃ result ∈ rs, result.canon = x) ∧
      Output.ofResults rs = match listed with
        | [result] => .rows result
        | [] => .unmodeled "the model gives no result for this query"
        | first :: second :: rest => .oneOf (first :: second :: rest) := by
  refine ⟨Output.listedResults rs, fun x => ?_, rfl⟩
  rw [Output.listedResults, (Bags.stableSort_perm _ _).mem_iff, List.mem_eraseDups, List.mem_map]

/-- For every list of results, {name}`Output.ofResults` of it is no error ({name}`Output.isError`
is false). Proof sketch: it is rows, a choice of results, or unmodeled. -/
theorem Output.isError_ofResults (rs : List (Bags.Ranked (List Value))) : (Output.ofResults rs).isError = false := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  rw [eq]
  match listed with
  | [] => simp [Output.isError]
  | [result] => simp [Output.isError]
  | first :: second :: rest => simp [Output.isError]

/-- For every result {lit}`result`, the results that {name}`Output.ofResults` lists for the list of
it alone ({name}`Output.listedResults`) are its canonical form ({name}`Bags.Ranked.canon`) alone.
Proof sketch: sorting preserves the singleton by permutation. -/
@[simp] theorem Output.listedResults_singleton (result : Bags.Ranked (List Value)) :
    Output.listedResults [result] = [result.canon] := by
  unfold Output.listedResults
  apply List.perm_singleton.mp
  exact Bags.stableSort_perm _ [result.canon]

/-- For every result {lit}`result`, {name}`Output.ofResults` of the list of it alone is
{name}`Output.rows` of its canonical form ({name}`Bags.Ranked.canon`). Proof sketch: the list of
one result, sorted and without repeats, is the list of its canonical form. -/
theorem Output.ofResults_singleton (result : Bags.Ranked (List Value)) :
    Output.ofResults [result] = .rows result.canon := by
  simp [Output.ofResults]

/-- For every list of rows, the bag of the rows ({name}`Output.bag`) has a row
({name}`Output.hasRows`) exactly when the list is not empty. Proof sketch: the canonical form
keeps the rows ({name}`Bags.Ranked.toBag_canon`). -/
@[simp] theorem Output.hasRows_bag (rows : List (List Value)) :
    (Output.bag rows).hasRows permits = !rows.isEmpty := by
  simp [Output.bag, Output.hasRows, Output.returnsResult, Bags.Ranked.toBag_canon]
  rw [Bags.Ranked.toBag_oneGroup, Bags.Bag.card_ofList]
  cases rows <;> rfl

/-- For every list of rows, the bag of the rows ({name}`Output.bag`) has no row
({name}`Output.hasNoRows`) exactly when the list is empty. Proof sketch: as
{name}`Output.hasRows_bag`. -/
@[simp] theorem Output.hasNoRows_bag (rows : List (List Value)) :
    (Output.bag rows).hasNoRows permits = rows.isEmpty := by
  simp [Output.bag, Output.hasNoRows, Output.returnsResult, Bags.Ranked.toBag_canon]
  rw [Bags.Ranked.toBag_oneGroup, Bags.Bag.card_ofList]
  cases rows <;> rfl

/-- For every two lists of rows, their bags ({name}`Output.bag`) are equal exactly when one list
is a permutation of the other. Proof sketch: equal canonical forms have equal bags of rows
({name}`Bags.Ranked.toBag_canon`), and the bags of two lists are equal exactly when the lists are
permutations ({name}`Bags.Bag.ofList_eq_iff`). -/
theorem Output.bag_eq_iff_perm (first second : List (List Value)) :
    Output.bag first = Output.bag second ↔ first.Perm second := by
  constructor
  · intro same
    injection same with canonical
    have rows := congrArg Bags.Ranked.toBag canonical
    rw [Bags.Ranked.toBag_canon, Bags.Ranked.toBag_canon] at rows
    rw [Bags.Ranked.toBag_oneGroup, Bags.Ranked.toBag_oneGroup] at rows
    exact Bags.Bag.ofList_eq_iff.mp rows
  · intro perm
    unfold Output.bag
    rw [Bags.Bag.ofList_eq_iff.mpr perm]

/-- For every ranked result: it permits the list of its rows in the order of its sample
({name}`sampleRows`, {name}`Bags.Ranked.arrange`). So a claim about each list that a result
permits holds for the rows that the model gives to a program. Proof sketch:
{name}`Bags.Ranked.arrange_flatMap_sample`. -/
theorem arrange_sampleRows (result : Bags.Ranked (List Value)) : result.arrange (sampleRows result) :=
  Bags.Ranked.arrange_flatMap_sample _ result

end Belay.Sqlite.Model
