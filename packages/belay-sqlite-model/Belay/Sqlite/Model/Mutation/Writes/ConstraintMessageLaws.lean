module

public import Belay.Sqlite.Model.Mutation.Writes.FailureModel
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.FailureModel
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

namespace LiteralData

/-- For all predicates {lit}`keep` and {lit}`test` over a list: no element passes {lit}`keep` and
{lit}`test`, and no element fails {lit}`keep` and passes {lit}`test`, exactly when no element
passes {lit}`test`. Proof sketch: by cases on {lit}`keep` of each element. -/
theorem findIdx?_split_eq_none_iff {α : Type} (list : List α) (keep test : α → Bool) :
    (list.findIdx? (fun x => keep x && test x) = none ∧ list.findIdx? (fun x => !keep x && test x) = none) ↔
      list.findIdx? test = none := by
  simp only [List.findIdx?_eq_none_iff]
  constructor
  · intro ⟨kept, other⟩ x member
    cases found : keep x
    · simpa [found] using other x member
    · simpa [found] using kept x member
  · intro none
    exact ⟨fun x member => by simp [none x member], fun x member => by simp [none x member]⟩

/-- For every function {lit}`kindOf` to {name}`ColumnKind` and predicate {lit}`test` over a
list: for each of the three kinds, {lit}`find?` finds no element of the kind that passes
{lit}`test`, exactly when it finds no element that passes {lit}`test`. Proof sketch: by cases on
the kind of each element. -/
theorem find?_kinds_eq_none_iff {α : Type} (list : List α) (kindOf : α → ColumnKind) (test : α → Bool) :
    (list.find? (fun x => kindOf x == .ordinary && test x) = none ∧
      list.find? (fun x => kindOf x == .virtual && test x) = none ∧
      list.find? (fun x => kindOf x == .stored && test x) = none) ↔ list.find? test = none := by
  simp only [List.find?_eq_none]
  constructor
  · rintro ⟨ordinary, virtual, stored⟩ x member
    cases found : kindOf x
    · simpa [found] using ordinary x member
    · simpa [found] using virtual x member
    · simpa [found] using stored x member
  · intro none
    exact ⟨fun x member => by simp [none x member], fun x member => by simp [none x member],
      fun x member => by simp [none x member]⟩

/-- For every table: {name}`notNullFailures` is empty exactly when {name}`allNullFailures` is
empty. Proof sketch: for each row, the ordinary and the generated columns cover each column
({name}`findIdx?_split_eq_none_iff`). -/
theorem notNullFailures_eq_nil_iff (table : Table) : notNullFailures table = [] ↔ allNullFailures table = [] := by
  simp only [notNullFailures, allNullFailures, nullFailuresWhere, List.append_eq_nil_iff, List.filterMap_eq_nil_iff,
    Option.map_eq_none_iff, ← forall_and]
  refine forall_congr' fun row => imp_congr_right fun _ => ?_
  simpa [nullColumn] using findIdx?_split_eq_none_iff (table.shape.columns.zip row.values)
    (fun pair => pair.1.kind == .ordinary) (fun pair => pair.1.notNull && pair.2 == .null)

/-- For every table: {name}`earlyTypeFailures` and {name}`lateTypeFailures` are both empty exactly
when {name}`allStrictFailures` is empty. Proof sketch: with or without a generated column, the two
lists hold the failures of the three kinds of columns, which cover each column
({name}`find?_kinds_eq_none_iff`). -/
theorem typeFailures_eq_nil_iff (table : Table) :
    (earlyTypeFailures table = [] ∧ lateTypeFailures table = []) ↔ allStrictFailures table = [] := by
  have kinds : (strictFailuresOf .ordinary table = [] ∧ strictFailuresOf .virtual table = [] ∧
      strictFailuresOf .stored table = []) ↔ allStrictFailures table = [] := by
    simp only [strictFailuresOf, allStrictFailures, List.filterMap_eq_nil_iff, Option.map_eq_none_iff, ← forall_and]
    refine forall_congr' fun row => imp_congr_right fun _ => ?_
    simpa [strictColumn] using find?_kinds_eq_none_iff ((table.shape.columns.zip row.values).zipIdx)
      (fun entry => entry.1.1.kind) (fun entry => !entry.1.1.strictType.all (·.fits entry.1.2))
  rw [← kinds]
  unfold earlyTypeFailures lateTypeFailures
  split <;> simp only [List.append_eq_nil_iff, true_and, and_left_comm, and_comm]

/-- For every flag, list of keys and table: {name}`tableFailuresWith` is empty exactly when the
list of the same failures in the order NOT NULL, types, CHECK, rowid, keys is empty. Proof sketch:
emptiness of a concatenation does not depend on the order of its parts;
{name}`notNullFailures_eq_nil_iff` and {name}`typeFailures_eq_nil_iff` replace the groups by the
checks over every column. -/
theorem tableFailuresWith_eq_nil_iff_ordered (lateFirst : Bool) (keys : List UniqueKey) (table : Table) :
    tableFailuresWith lateFirst keys table = [] ↔ (allNullFailures table ++ allStrictFailures table ++
      table.rows.filterMap (fun row => (failingCheck table.shape row).map (.check ·.label)) ++
      (if rowidsDistinct table then [] else [.rowid]) ++
      (match failingKeys keys table with | [] => [] | failing@(_ :: _) => [.keys failing])) = [] := by
  have types := typeFailures_eq_nil_iff table
  simp only [List.append_eq_nil_iff, ← notNullFailures_eq_nil_iff, ← types, tableFailuresWith, beforeRowidFailures,
    afterRowidFailures]
  cases lateFirst <;> simp only [Bool.false_eq_true, ↓reduceIte, and_assoc, and_left_comm, and_comm, true_and]
  all_goals cases failingKeys keys table <;> rfl

/-- For every list of keys and table: {name}`failingKeys` is empty exactly when
{name}`keysUnique` is {lean}`true`. Proof sketch: both say that each key passes
{name}`uniqueRows`; a key and its position in {lit}`zipIdx` give one another. -/
theorem failingKeys_eq_nil_iff (keys : List UniqueKey) (table : Table) :
    failingKeys keys table = [] ↔ keysUnique keys table = true := by
  simp only [failingKeys, keysUnique, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.all_eq_true,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro all key member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have : (key, index) ∈ keys.zipIdx := by simp [List.mem_zipIdx_iff_getElem?, found]
    simpa using all _ this
  · intro all pair member
    exact all _ (List.fst_mem_of_mem_zipIdx member)

/-- For every flag, list of keys and table: {name}`tableFailuresWith` is empty exactly when the
table passes {name}`constraints` of the keys and {name}`rowidsDistinct`, the checks with which a
write fails. So the failures are those of the write's own checks, not of a second definition.
Proof sketch: the order of the failures does not matter
({name}`tableFailuresWith_eq_nil_iff_ordered`); each
part of the list is empty exactly when its check passes; NOT NULL and CHECK compare
by the first failing element, and the keys by {name}`failingKeys_eq_nil_iff`. -/
theorem tableFailuresWith_eq_nil_iff (lateFirst : Bool) (keys : List UniqueKey) (table : Table) :
    tableFailuresWith lateFirst keys table = [] ↔ (constraints keys table && rowidsDistinct table) = true := by
  have keysNil := failingKeys_eq_nil_iff keys table
  rw [tableFailuresWith_eq_nil_iff_ordered]
  simp only [allNullFailures, allStrictFailures, List.append_eq_nil_iff, List.filterMap_eq_nil_iff, Option.map_eq_none_iff,
    constraints, notNullRows, typedRows, checkedRows, checksHold_eq, typesFit, Bool.and_eq_true,
    List.all_eq_true, nullColumn, List.findIdx?_eq_none_iff, failingCheck, List.find?_eq_none,
    strictColumn, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨nulls, types⟩, checks⟩, rowids⟩, keyFails⟩
    refine ⟨⟨⟨⟨fun row hrow pair hpair => ?_, fun row hrow pair hpair => ?_⟩, fun row hrow check hcheck => ?_⟩,
      keysNil.mp ?_⟩, ?_⟩
    · have := nulls row hrow pair hpair; revert this; cases pair.1.notNull <;> simp
    · obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp hpair
      have := types row hrow (pair, index) (by simp [List.mem_zipIdx_iff_getElem?, found]); simpa using this
    · have := checks row hrow check hcheck; simpa using this
    · split at keyFails <;> simp_all
    · revert rowids; split <;> simp_all
  · rintro ⟨⟨⟨⟨nulls, types⟩, checks⟩, keysOk⟩, rowids⟩
    refine ⟨⟨⟨⟨fun row hrow pair hpair => ?_, fun row hrow pair hpair => ?_⟩, fun row hrow check hcheck => ?_⟩,
      by simp [rowids]⟩, ?_⟩
    · have := nulls row hrow pair hpair; revert this; cases pair.1.notNull <;> simp
    · have := types row hrow pair.1 (List.fst_mem_of_mem_zipIdx hpair); simpa using this
    · have := checks row hrow check hcheck; simpa using this
    · rw [keysNil.mpr keysOk]

/-- For every flag, list of keys and table that fails {name}`constraints` of the keys or
{name}`rowidsDistinct`: {name}`firstFailureWith` gives some failure. Proof sketch: the head of a
list is none only when the list is empty, which {name}`tableFailuresWith_eq_nil_iff` excludes. -/
theorem firstFailureWith_isSome {lateFirst : Bool} {keys : List UniqueKey} {table : Table}
    (fails : ¬(constraints keys table && rowidsDistinct table) = true) :
    (firstFailureWith lateFirst keys table).isSome := by
  cases found : firstFailureWith lateFirst keys table with
  | some _ => rfl
  | none =>
    rw [firstFailureWith, List.head?_eq_none_iff, tableFailuresWith_eq_nil_iff] at found
    exact absurd found fails

/-- For every list of keys and table: {name}`firstFailure` is none exactly when the table passes
{name}`constraints` of the keys and {name}`rowidsDistinct`. Proof sketch: the head of a list is
none exactly when the list is empty ({name}`tableFailuresWith_eq_nil_iff`). -/
theorem firstFailure_eq_none_iff (keys : List UniqueKey) (table : Table) :
    firstFailure keys table = none ↔ (constraints keys table && rowidsDistinct table) = true := by
  rw [firstFailure, firstFailureWith, List.head?_eq_none_iff, tableFailuresWith_eq_nil_iff]

/-- For every list of keys and table that fails {name}`constraints` of the keys or
{name}`rowidsDistinct`: {name}`firstFailure` gives some failure. Proof sketch: it is
{name}`firstFailureWith_isSome` for one flag. -/
theorem firstFailure_isSome {keys : List UniqueKey} {table : Table}
    (fails : ¬(constraints keys table && rowidsDistinct table) = true) : (firstFailure keys table).isSome :=
  firstFailureWith_isSome fails

/-- For every table shape and row: if {name}`rowFailure` gives none, then the row has no NULL in
a NOT NULL column ({name}`nullColumn` is none), and it passes {name}`typesFit` and
{name}`checksHold`. Proof sketch: a table of the row alone passes {name}`constraints`
({name}`firstFailure_eq_none_iff`), whose checks of the one row are these three. -/
theorem rowFailure_eq_none {shape : CatalogTable} {row : Row} (passes : rowFailure shape row = none) :
    nullColumn shape.columns row.values = none ∧ typesFit shape row = true ∧ checksHold shape row = true := by
  have holds := (firstFailure_eq_none_iff _ _).mp passes
  simp only [constraints, notNullRows, typedRows, checkedRows, Bool.and_eq_true, List.all_cons, List.all_nil,
    Bool.and_true] at holds
  obtain ⟨⟨⟨⟨nulls, types⟩, checks⟩, _⟩, _⟩ := holds
  refine ⟨?_, types, checks⟩
  simp only [nullColumn, List.findIdx?_eq_none_iff]
  intro pair member
  have := (List.all_eq_true.mp nulls) pair member
  revert this; cases pair.1.notNull <;> simp

end LiteralData

/-- For every catalog, table position and failure: {name}`Catalog.candidates` is not empty. Proof
sketch: by cases on the keyed candidates; an empty list gives the one candidate of the row. -/
theorem Catalog.candidates_ne_nil (catalog : Catalog) (table : Nat) (failure : TableFailure) :
    catalog.candidates table failure ≠ [] := by
  unfold Catalog.candidates; split <;> simp

/-- For every catalog, table position, flag and failure: {name}`Catalog.rowCandidates` is not
empty. Proof sketch: by cases on the failure; keys that are not empty map to a list that is not
empty, and each other case is {name}`Catalog.candidates_ne_nil`. -/
theorem Catalog.rowCandidates_ne_nil (catalog : Catalog) (table : Nat) (exact : Bool) (failure : TableFailure) :
    catalog.rowCandidates table exact failure ≠ [] := by
  cases failure with
  | keys failing =>
    cases failing with
    | nil => exact Catalog.candidates_ne_nil _ _ _
    | cons first rest => cases exact <;> simp [Catalog.rowCandidates, Catalog.candidates_ne_nil]
  | notNull _ | strictType _ _ | check _ | rowid =>
    simp only [Catalog.rowCandidates]; exact Catalog.candidates_ne_nil _ _ _

/-- For every catalog, table position, keys, assigned columns, positions and tables {lit}`before` and {lit}`result`:
if the result fails {name}`LiteralData.constraints` of the keys or
{name}`LiteralData.rowidsDistinct`, then the candidates of {name}`Catalog.updateReport` are not empty. Proof sketch: the list of failures is
not empty ({name}`LiteralData.tableFailuresWith_eq_nil_iff` for the fallback), and each failure has
candidates ({name}`Catalog.rowCandidates_ne_nil`). -/
theorem Catalog.updateReport_ne_nil {catalog : Catalog} {table : Nat} {keys : List UniqueKey}
    {assigned positions : List Nat} {before result : Table}
    (fails : ¬(LiteralData.constraints keys result && LiteralData.rowidsDistinct result) = true) :
    (catalog.updateReport table keys assigned positions before result).candidates ≠ [] := by
  simp only [Catalog.updateReport]
  split
  · rename_i none
    have nonempty : LiteralData.tableFailuresWith (result.shape.updateRunsChecks assigned) keys result ≠ [] :=
      fun empty => fails ((LiteralData.tableFailuresWith_eq_nil_iff _ _ _).mp empty)
    obtain ⟨first, rest, split⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [split, List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Catalog.rowCandidates_ne_nil _ _ _ _) _
  · rename_i first rest _
    simp only [List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Catalog.rowCandidates_ne_nil _ _ _ _) _

/-- For every table position and optional failure that is some: the candidates of the failure
({name}`Catalog.candidates`), or none for no failure, are not empty. Proof sketch: the failure is
some, so the candidates are those of {name}`Catalog.candidates_ne_nil`. -/
theorem candidates_getD_ne_nil {catalog : Catalog} {target : Nat} {failure : Option TableFailure}
    (found : failure.isSome) : (failure.map (catalog.candidates target)).getD [] ≠ [] := by
  cases failure with
  | none => simp at found
  | some failure => simpa using Catalog.candidates_ne_nil catalog target failure

namespace LiteralData

/-- For every list of keys, table and rows: if the table with the rows of {name}`checkedPrefix`
inserted fails {name}`constraints` of the keys or {name}`rowidsDistinct`, then
{name}`insertFailure` gives some failure. Proof sketch: the fallback of {name}`insertFailure` is
{name}`firstFailure` of that table ({name}`firstFailure_isSome`). -/
theorem insertFailure_isSome {keys : List UniqueKey} {table : Table} {values : List (List Value)}
    (fails : ¬(constraints keys (inserted table (checkedPrefix table values)) &&
      rowidsDistinct (inserted table (checkedPrefix table values))) = true) :
    (insertFailure keys table values).isSome := by
  unfold insertFailure
  have whole := firstFailure_isSome fails
  simp only [Option.orElse]
  split
  · rfl
  · exact whole

/-- For every flag, list of keys, table, row and error: if {name}`checkedRow` fails with the error,
then {name}`firstFailureWith` of the flag and the table gives some failure. Proof sketch:
{name}`checkedRow` fails only when the table fails its checks, and then
{name}`firstFailureWith_isSome` applies. -/
theorem checkedRow_failure {lateFirst : Bool} {keys : List UniqueKey} {next : Table} {written : Row}
    {reason : ExecutionError} (failed : checkedRow keys next written = .error reason) :
    (firstFailureWith lateFirst keys next).isSome := by
  simp only [checkedRow] at failed
  split at failed
  · simp at failed
  · exact firstFailureWith_isSome (by assumption)

/-- For every row of an INSERT with clauses or algorithms and every error other than
{name}`ExecutionError.datatypeMismatch`: if {name}`upsertRow` fails with the error, then
{name}`upsertRowFailure` gives some failure. Proof sketch: follow the branches of
{name}`upsertRow`; a row that fails by itself has its {name}`rowFailure`
({name}`rowFailure_eq_none` gives the converse), a key that blocks the row is in the list of
conflicting keys, and a failed {name}`checkedRow` has a {name}`firstFailure`
({name}`checkedRow_failure`). -/
theorem upsertRowFailure_isSome {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table : Table} {values : List Value} {reason : ExecutionError}
    (failed : upsertRow context keys policy clauses table values = .error reason) (typed : reason ≠ .datatypeMismatch) :
    (upsertRowFailure context keys policy clauses table values).isSome := by
  unfold upsertRowFailure
  cases single : rowFailure table.shape (proposedRow table values) with
  | some _ => simp [single]
  | none =>
    obtain ⟨nulls, types, checks⟩ := rowFailure_eq_none single
    simp only [single, Option.orElse]
    unfold upsertRow at failed
    by_cases alias : aliasMismatch table.shape values = true
    · simp only [alias, ↓reduceIte] at failed; exact absurd (by injection failed with failed; exact failed.symm) typed
    simp only [alias, nulls, types, checks, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at failed
    cases found : handlingClause keys clauses table (proposedRow table values) with
    | some pair =>
      obtain ⟨clause, existing⟩ := pair
      simp only [found] at failed ⊢
      cases action : clause.action with
      | nothing => simp [action] at failed
      | update assignments filter =>
        simp only [action, updateExisting] at failed ⊢
        split at failed
        · simp at failed
        · split at failed
          · exact absurd (by injection failed with failed; exact failed.symm) typed
          · exact checkedRow_failure failed
    | none =>
      simp only [found, insertChecked] at failed ⊢
      cases blocking : blockingKey keys policy.keys table (proposedRow table values) with
      | some index =>
        have member := List.mem_of_find?_eq_some blocking
        have holds := List.find?_some blocking
        split
        · rename_i empty
          have := List.filter_eq_nil_iff.mp empty index member
          simp_all
        · rfl
      | none =>
        simp only [blocking] at failed
        split
        · exact checkedRow_failure failed
        · rfl

/-- For every table, list of rows, error, table {lit}`reached` and written rows: if
{name}`upsertSummary` of the steps ({name}`upsertSteps`) fails with the error, then the steps
have a last step, and {name}`upsertRow` of its table and values fails with the same error. Proof
sketch: induction over the rows; the steps end at the first row that fails. -/
theorem upsertSteps_error {context : Resolved.EvalContext} {keys : List UniqueKey}
    {policy : Resolved.ConflictPolicy} {clauses : List Resolved.ConflictClause} :
    ∀ {table : Table} {rows : List (List Value)} {reason : ExecutionError} {reached : Table} {written : List Row},
    upsertSummary table (upsertSteps context keys policy clauses table rows) = .error (reason, reached, written) →
    ∃ step, (upsertSteps context keys policy clauses table rows).getLast? = some step ∧
      upsertRow context keys policy clauses step.before step.values = .error reason := by
  intro table rows
  induction rows generalizing table with
  | nil => simp [upsertSteps, upsertSummary]
  | cons values rest restError =>
    intro reason reached written summary
    simp only [upsertSteps] at summary ⊢
    cases row : upsertRow context keys policy clauses table values with
    | error error =>
      simp only [row, upsertSummary] at summary ⊢
      injection summary with summary; injection summary with summary
      exact ⟨_, rfl, by simp [row, summary]⟩
    | ok pair =>
      obtain ⟨next, out⟩ := pair
      simp only [row, upsertSummary] at summary ⊢
      split at summary
      · rename_i later laterReached laterWritten laterSummary
        injection summary with summary; injection summary with same _
        obtain ⟨step, last, stepError⟩ := restError laterSummary
        refine ⟨step, ?_, same ▸ stepError⟩
        cases steps : upsertSteps context keys policy clauses next rest with
        | nil => simp [steps] at last
        | cons _ _ => simp_all [List.getLast?_cons_cons]
      · simp at summary

/-- The first alias mismatch ends the prefix checked for constraint errors.
Proof sketch: unfold the prefix selection. -/
theorem checkedPrefix_eq (table : Table) (values : List (List Value)) :
    checkedPrefix table values =
      match values.findIdx? (aliasMismatch table.shape) with
      | some index => values.take index
      | none => values := by rfl

end LiteralData
end Belay.Sqlite.Model
