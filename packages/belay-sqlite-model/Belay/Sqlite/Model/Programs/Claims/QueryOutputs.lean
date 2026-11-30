import Belay.Sqlite.Model.Programs.Scripts.Output
import Belay.Sqlite.Model.Bags.ForallArrange

set_option doc.verso true

/-! What the output of a query says about its rows, for every result that SQLite may give: which
statements only read, and whether an output has rows or has none. The surface states queries as
propositions with them ({lit}`Holds`, {lit}`Empty` and {lit}`Fails`). -/

namespace Belay.Sqlite.Model

/-- Whether the output says that each result that SQLite may give has a row: ranked rows with
at least one row ({name}`Bags.Ranked.toBag`), or at least one result, each with a row. It is false
on {name}`Output.permitted`, which lists one result and not each result. -/
def Output.hasRows : Output → Bool
  | .rows found => found.toBag.card != 0
  | .oneOf results => !results.isEmpty && results.all (·.toBag.card != 0)
  | .done _ | .error _ | .unmodeled _ | .permitted _ => false

/-- Whether the output says that each result that SQLite may give has no row: ranked rows
without a row, or at least one result, of which none has a row. It is false on
{name}`Output.permitted`. -/
def Output.hasNoRows : Output → Bool
  | .rows found => found.toBag.card == 0
  | .oneOf results => !results.isEmpty && results.all (·.toBag.card == 0)
  | .done _ | .error _ | .unmodeled _ | .permitted _ => false

/-- For each output, {name}`Output.hasRows` and {name}`Output.hasNoRows` are not both true. Proof
sketch: by cases on the output; for {name}`Output.oneOf`, the first result is empty and not
empty. -/
theorem Output.hasRows_not_hasNoRows (output : Output) (rows : output.hasRows = true) :
    output.hasNoRows = false := by
  cases output with
  | rows found => simp_all [Output.hasRows, Output.hasNoRows]
  | oneOf results =>
    cases results with
    | nil => simp [Output.hasRows] at rows
    | cons first rest => simp_all [Output.hasRows, Output.hasNoRows]
  | done _ | error _ | unmodeled _ | permitted _ => simp [Output.hasRows] at rows

/-- For each output: if {name}`Output.hasRows` is true, then {name}`Output.isError` is false.
Proof sketch: by cases on the output. -/
theorem Output.hasRows_not_isError (output : Output) (rows : output.hasRows = true) : output.isError = false := by
  cases output <;> simp_all [Output.hasRows, Output.isError]

/-- For each output: if {name}`Output.hasNoRows` is true, then {name}`Output.isError` is false.
Proof sketch: by cases on the output. -/
theorem Output.hasNoRows_not_isError (output : Output) (empty : output.hasNoRows = true) : output.isError = false := by
  cases output <;> simp_all [Output.hasNoRows, Output.isError]

/-- {lit}`output.returnsResult Q`: the output is one successful ranked result that has the
property {lit}`Q`, or a nonempty choice of ranked results that all have it. In terms of the
formula:

* {name}`Output.rows` with the ranked rows {lit}`result`: {lit}`Q result`;
* {name}`Output.oneOf` with the results {lit}`results`: the list is not empty and each result
  in it satisfies {lit}`Q`;
* {name}`Output.done`, {name}`Output.error`, {name}`Output.unmodeled` and
  {name}`Output.permitted`: false, for every {lit}`Q`, also for {lit}`fun _ => True`. An output
  {name}`Output.permitted` gives one result and does not list the others, so a claim about each
  result is proved over the meaning of the query.

The property reads a ranked result ({name}`Bags.Ranked`): its tie groups, the bag of all its rows
({name}`Bags.Ranked.toBag`), or the lists that it permits ({name}`Bags.Ranked.arrange`). An empty
choice is false, not true without a check. For example, {lean}`Output.bag [[.integer 1]]`
returns a result with one row, and {lean}`Output.error 1` returns no result. Use
{lit}`fun _ => True` when only success matters. -/
def Output.returnsResult (property : Bags.Ranked (List Value) → Prop) : Output → Prop
  | .rows found => property found
  | .oneOf results => results ≠ [] ∧ ∀ result ∈ results, property result
  | .done _ | .error _ | .unmodeled _ | .permitted _ => False

/-- {name}`Output.returnsResult` is decidable for each output when its property is decidable: the
check decides the property of the ranked rows, or of each result of a choice. So {lit}`decide`
proves a claim about a computed output. -/
instance (property : Bags.Ranked (List Value) → Prop) [DecidablePred property] (output : Output) :
    Decidable (output.returnsResult property) :=
  match output with
  | .rows found => inferInstanceAs (Decidable (property found))
  | .oneOf results => inferInstanceAs (Decidable (results ≠ [] ∧ ∀ result ∈ results, property result))
  | .done _ | .error _ | .unmodeled _ | .permitted _ => isFalse id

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

/-- For each output: {name}`Output.hasRows` is true exactly when the output returns a result
with at least one row ({name}`Output.returnsResult`). Proof sketch: by cases on the output. -/
theorem Output.hasRows_iff_returnsResult (output : Output) :
    output.hasRows = true ↔ output.returnsResult (·.toBag.card ≠ 0) := by
  cases output <;> simp [Output.hasRows, Output.returnsResult]

/-- For each output: {name}`Output.hasNoRows` is true exactly when the output returns a result
without rows ({name}`Output.returnsResult`). Proof sketch: by cases on the output. -/
theorem Output.hasNoRows_iff_returnsResult (output : Output) :
    output.hasNoRows = true ↔ output.returnsResult (·.toBag.card = 0) := by
  cases output <;> simp [Output.hasNoRows, Output.returnsResult]

/-- {lit}`output.returnsBag rows`: the output returns a result ({name}`Output.returnsResult`), and
each ranked result that SQLite may give has the rows {lit}`rows` in some order: the bag of all its
rows ({name}`Bags.Ranked.toBag`) is the bag of {lit}`rows`. The claim says nothing about the
order of the rows. For example, {lean}`Output.bag [[.integer 2], [.integer 1]]` returns the bag
of {lit}`[[.integer 1], [.integer 2]]`. -/
def Output.returnsBag (rows : List (List Value)) (output : Output) : Prop :=
  output.returnsResult fun result => result.toBag = Bags.Bag.ofList rows

/-- {name}`Output.returnsBag` is decidable: the check compares the bags of rows by their
samples ({name}`Resolved.rowBagDecEq`). -/
instance (rows : List (List Value)) (output : Output) : Decidable (output.returnsBag rows) :=
  inferInstanceAs (Decidable (output.returnsResult _))

/-- {lit}`output.returnsLists Q`: the output returns a result ({name}`Output.returnsResult`), and
each list of rows that SQLite may give for it has the property {lit}`Q`: each list that a ranked
result of the output permits ({name}`Bags.Ranked.arrange`). This is the claim of an application
that reads the rows in the order that SQLite gives them. For example, an {lit}`ORDER BY` whose
terms separate each two rows permits one list, and a result of two different rows without
{lit}`ORDER BY` permits both orders of the rows. The claim is decidable when {lit}`Q` is: the
decision checks each order of each group ({name}`Bags.Ranked.decidableForallArrange`), so
{lit}`decide` suits it only for small groups. Use {name}`Output.returnsBag` or
{name}`Output.returnsResult` when the claim does not depend on the order. -/
abbrev Output.returnsLists (property : List (List Value) → Prop) (output : Output) : Prop :=
  output.returnsResult fun result => ∀ rows, result.arrange rows → property rows

/-- For each output: {name}`Output.isError` is true exactly when the output returns an error with
any code ({name}`Output.returnsError`). Proof sketch: by cases on the output. -/
theorem Output.isError_iff_returnsError (output : Output) :
    output.isError = true ↔ output.returnsError fun _ => True := by
  cases output <;> simp [Output.isError, Output.returnsError]

end Belay.Sqlite.Model
