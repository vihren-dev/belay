import Belay.Sqlite.Model.Programs.Scripts.StatementOutput

set_option doc.verso true

/-! The results that SQLite may give for a statement that runs (ADR 0018, D6, ADR 0034): for a
query, one ranked result ({name}`Belay.Sqlite.Model.Bags.Ranked`) for each choice of rows that a
window may make, each tie group a bag. The conformance harness checks that one of them permits
SQLite's rows, and the user surface shows them as one output (ADR 0017, D3). -/

namespace Belay.Sqlite.Model

/-- The results that SQLite may give for a statement with the values bound to its parameters,
for a query that succeeds
({name}`Resolved.Query.possibleOn`); none for every other statement and for a query that fails. -/
def possibleOutput (clock : Int) (parameters : List Value) (statement : Resolved.Statement) (before : SqlState)
    (transition : SqlTransition) (initial : Option Database := none) : Option (List (Bags.Ranked ResultRow)) :=
  match statement, transition with
  | .query query subqueries, .next _ =>
    query.possibleOn clock (before.counters.view statement.counterReads) parameters before.database subqueries initial
  | .query .., .halt _ => none
  | .createTable .., _ | .createView .., _ | .createIndex .., _ | .createTrigger .., _ | .addColumn .., _ | .rewrite _, _ | .dropColumn .., _ | .drop .., _ | .begin, _
  | .commit, _ | .rollback, _ | .insert .., _ | .upsert .., _ | .insertSelect .., _ | .update .., _ | .delete .., _ | .prepareError _, _
  | .setting .., _ => none

end Belay.Sqlite.Model
