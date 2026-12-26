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
    ¬ (Output.oneOf []).returnsResult (fun _ => False) (fun _ => True) ∧
      ¬ (sample.run (sql r"SELECT 1; SELECT 2")).returnsResult (fun _ => True) := by
  decide +kernel

/-- The query of the values of the items. -/
abbrev itemsScript : Script := sql r"SELECT value FROM items"

/-- The SELECT result bridge applies to this script for every database, environment and
property of each allowed row list. Proof sketch: specialize {name}`Run.returnsResult_query_iff`. -/
theorem bridge_instance (db : Database) (env : Env)
    (property : List (List Value) → Prop) :
    (db.run (query itemsScript) env).returnsResult (fun result => ∀ xs, result.arrange xs → property xs) ↔
      (query itemsScript).check (fun result _ => match result with
        | .ok rows => property rows | .error _ => False) (ExecutionContext.initial db env) :=
  Run.returnsResult_query_iff rfl db env property

open Check

/-- Screen a continuation against the concrete replies of a descriptor.
No additional rankings are requested in this test. -/
private def screen (out : Output) (p : Reply → Prop) [DecidablePred p] : TestOutcome :=
  (SufficientTest.choices (fun _ => False) p (fun _ => inferInstance) out).outcome

-- Passing one order leaves another order unchecked. A failing order is a witness.
#guard screen (Output.bag [[.integer 1], [.integer 2]]) (fun _ => True) == .undecided
#guard screen (Output.bag [[.integer 1], [.integer 2]]) (fun _ => False) == .fails
-- Equal rows admit a single list, and a choice of two singletons can be checked in full.
#guard screen (Output.bag [[.integer 1], [.integer 1]]) (fun _ => True) == .holds
#guard screen (.oneOf [orderedResult [[1]], orderedResult [[2]]]) (fun r => r ≠ .rows [[2]]) == .fails
-- Predicate results may have further choices beyond the sample.
#guard screen (.permitted []) (fun _ => True) == .undecided
#guard screen (.permitted []) (fun _ => False) == .fails

#print axioms rows_observed
#print axioms lists_observed
#print axioms choice_observed
#print axioms error_observed
#print axioms unmodeled_observed
#print axioms no_single_result
#print axioms bridge_instance

end SelectRunObservations
