import Belay

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Checks of the run observations of ADR 0027 D2 ({lit}`Run.returnsResult`, {lit}`Run.returnsRows`,
{lit}`Run.returnsLists` and {lit}`Run.returnsError`) and of the claims {lit}`Holds`, {lit}`Empty` and {lit}`Fails`, which are
abbreviations of them. The probes run the model on a concrete database for each output shape: rows, a
choice of results, an error, an unmodeled stop, an empty choice and more than one output. -/

namespace SelectRunObservations
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- Two non-NULL values, for a query whose one-row window has two permitted results. -/
def sample : Database := db! r"
  CREATE TABLE items(value INTEGER NOT NULL);
  INSERT INTO items VALUES (1), (2);"

/-- Rows: the run of a SELECT of both rows returns a result whose bag of rows
({name}`Bags.Ranked.toBag`) has two rows, each of one non-NULL cell, and {name}`Holds` holds. -/
theorem rows_observed :
    (sample.run (sql r"SELECT value FROM items")).returnsResult (·.toBag.card = 2) ∧
      (sample.run (sql r"SELECT value FROM items")).returnsRows (fun row => row.length = 1 ∧ ∀ cell ∈ row, cell ≠ .null) ∧
      Holds (sql r"SELECT value FROM items") sample := by
  decide +kernel

/-- Lists: without {lit}`ORDER BY`, SQLite may give the two rows in either order, so each list of rows
that the run permits has two rows ({name}`Run.returnsLists`), but not each list is {lit}`[[1], [2]]`.
With {lit}`ORDER BY value`, each list is {lit}`[[1], [2]]`. -/
theorem lists_observed :
    (sample.run (sql r"SELECT value FROM items")).returnsLists (·.length = 2) ∧
      ¬ (sample.run (sql r"SELECT value FROM items")).returnsLists (· = [[.integer 1], [.integer 2]]) ∧
      (sample.run (sql r"SELECT value FROM items ORDER BY value")).returnsLists
        (· = [[.integer 1], [.integer 2]]) := by
  decide +kernel

/-- A choice of results: the one-row window has two permitted results, so a property of every result
holds, one row in the bag of its rows, and a property of the first result alone does not, the bag of
the one row {lit}`[1]` ({name}`Run.returnsBag`). -/
theorem choice_observed :
    (sample.run (sql r"SELECT value FROM items LIMIT 1")).returnsResult (·.toBag.card = 1) ∧
      ¬ (sample.run (sql r"SELECT value FROM items LIMIT 1")).returnsBag [[.integer 1]] := by
  decide +kernel

/-- An error: a preparation error returns no result, also not an empty one, and returns the error with
code 1; {name}`Fails` holds and {name}`Belay.Sqlite.Empty` does not. -/
theorem error_observed :
    ¬ (sample.run (sql r"SELECT absent FROM missing")).returnsResult (fun _ => True) ∧
      (sample.run (sql r"SELECT absent FROM missing")).returnsError (· = 1) ∧
      Fails (sql r"SELECT absent FROM missing") sample ∧ ¬ Belay.Sqlite.Empty (sql r"SELECT absent FROM missing") sample := by
  decide +kernel

/-- An unmodeled stop: a read of the clock in the default environment returns neither a result nor an
error. -/
theorem unmodeled_observed :
    ¬ (sample.run (sql r"SELECT CURRENT_TIMESTAMP")).returnsResult (fun _ => True) ∧
      ¬ (sample.run (sql r"SELECT CURRENT_TIMESTAMP")).returnsError (fun _ => True) := by
  decide +kernel

/-- An empty choice and two outputs return no result: an empty list of alternatives does not satisfy a
property vacuously, and a script of two statements has no single observation. -/
theorem no_single_result :
    ¬ (Output.oneOf []).returnsResult (fun _ => True) ∧
      ¬ (sample.run (sql r"SELECT 1; SELECT 2")).returnsResult (fun _ => True) := by
  decide +kernel

/-- The query of the values of the items. -/
abbrev itemsScript : Script := sql r"SELECT value FROM items"

/-- For every SELECT statement, connection and database {lit}`catalog` with the catalog of the
connection, query {lit}`selected` without an aggregate and without DISTINCT to which the statement
resolves on the catalog of {lit}`catalog`, clock, index and values: the output of the step of the
statement on the connection is not a permitted result ({name}`Output.isPermitted`). Proof sketch:
the catalog fixes the resolution ({name}`select_resolution_of_same_catalog`), and
{name}`resolvedStepOutput_query_isPermitted` with
{name}`Resolved.Query.permittedOn_of_plain`. -/
theorem plain_not_permitted {statement : Syntax.Statement}
    (isQuery : statement.asQuery?.isSome = true) {connection : Connection} {catalog : Database}
    (same : connection.resolveState.catalog = (catalog.raw.connection {}).resolveState.catalog)
    {selected : Resolved.Query} {after : ResolveState}
    (found : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    (plain : selected.aggregate = false) (single : selected.distinct = none) {clock : Option Clock}
    {index : Nat} {parameters : List Value} :
    (runScriptStep runContext clock index connection statement parameters).output.isPermitted =
      false := by
  have equal := select_resolution_of_same_catalog runContext statement isQuery
    connection.resolveState (catalog.raw.connection {}).resolveState same
  rw [found] at equal
  obtain ⟨here, foundHere⟩ : ∃ here, resolveStatement runContext connection.resolveState
      statement = .ok (.query selected [], here) := by
    cases result : resolveStatement runContext connection.resolveState statement with
    | error _ => simp [result, Except.map] at equal
    | ok pair =>
      simp only [result, Except.map, Except.ok.injEq] at equal
      exact ⟨pair.2, by rw [← equal]⟩
  rw [runScriptStep_output_of_resolved foundHere]
  exact resolvedStepOutput_query_isPermitted fun _ =>
    Resolved.Query.permittedOn_of_plain plain single

/-- The successful-result bridge on a concrete SELECT: for every database with the catalog of
{name}`sample`, environment and property of a list of rows, the observation that the rows of the
result in the order of its sample ({name}`sampleRows`) have the property is the success claim of
{name}`Sql.check` from the new connection. The catalog premise makes the output a list of
results, not a permitted result ({name}`plain_not_permitted`). -/
theorem bridge_instance (db : Database) (env : Env) (schema : db.HasCatalog sample)
    (property : List (List Value) → Prop) :
    (db.run (query itemsScript) env).returnsResult (fun result => property (sampleRows result)) ↔
      (query itemsScript).check (fun result _ => match result with
        | .ok rows => property rows | .error _ => False) (ExecutionContext.initial db env) :=
  Run.returnsResult_query_iff rfl db env
    (plain_not_permitted (connection := db.raw.connection env.counters) (catalog := sample)
      (by decide +kernel) schema rfl rfl rfl) property

#print axioms rows_observed
#print axioms lists_observed
#print axioms choice_observed
#print axioms error_observed
#print axioms unmodeled_observed
#print axioms no_single_result
#print axioms plain_not_permitted
#print axioms bridge_instance

end SelectRunObservations
