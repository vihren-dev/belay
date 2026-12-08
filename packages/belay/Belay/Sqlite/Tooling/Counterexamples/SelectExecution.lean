import Belay.Sqlite.Programs.Scripts.RunResultSteps

set_option doc.verso true

/-! The execution rule of a SELECT for the run of a script (ADR 0027, D2 and D5): a single statement whose
output equals that of a ready query
({lit}`Belay.Sqlite.Model.Connection.SelectReady`) returns a result with a property exactly when
every result that the model permits for it has the property, when the model lists its results. The
rule reads the clock and the counters of the environment, so it holds for every environment, not
only the default one. A statement whose run certainly fails returns the error of a failing function,
and a statement that SQLite refuses to prepare returns the error of its resolution; neither returns
a result. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every script of one statement with its values, database, environment and property
{lit}`Q` of a result: when the output at the new connection equals the output of the query
statement, the named query has a clock value at index zero ({name}`statementClock`), and the
query is ready there ({name}`Connection.SelectReady`) with source rows {lit}`source` and bound
query {lit}`bound`, and has no permitted output ({name}`Resolved.Query.permittedOn`), the run of the
script ({name}`send`) returns a result with {lit}`Q` ({name}`Run.returnsResult`) exactly when every
result that the model permits for {lit}`bound` over the source rows
({name}`Resolved.Query.possibleResults`) has {lit}`Q`. Proof sketch:
{name}`Run.send_returnsResult_iff` reads the step, and {name}`Resolved.Query.returnsResult_possible`
its output. -/
theorem Run.send_returnsResult_select {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (db : Database) (env : Env) {query : Resolved.Query}
    {subqueries : List Resolved.Query} {value : Int} {source : Resolved.SourceRows}
    {bound : Resolved.Query}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (clocked : statementClock env.clock 0 (.query query subqueries) = some value)
    (ready : (db.raw.connection env.counters).SelectReady value parameters query subqueries source bound)
    (listed : query.permittedOn value
      ((db.raw.connection env.counters).state.counters.view (Resolved.Statement.query query
        subqueries).counterReads)
      parameters (db.raw.connection env.counters).state.database subqueries = none)
    (property : Bags.Ranked (List Value) → Prop) :
    (db.run script env).returnsResult property ↔
      ∀ result ∈ bound.possibleResults
        ((db.raw.connection env.counters).queryContextAt value parameters query subqueries) source.rows,
        property result := by
  have one : script.statements.length = 1 := by rw [head]; rfl
  rw [Run.send_returnsResult_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same]
  simp only [observed]
  rw [resolvedStepOutput_select env.clock 0 _ parameters clocked ready listed]
  exact bound.returnsResult_possible _ _ property

/-- For every script of one statement with its values, database, environment and property
{lit}`Q` of a result, under the premises of {name}`Run.send_returnsResult_select`: the run of the
program {name}`query` of the script returns a result with {lit}`Q` exactly when every result that
the model permits has {lit}`Q`. Proof sketch: {name}`Run.query_returnsResult_iff` reads the same
step as {name}`Run.send_returnsResult_select`. -/
theorem Run.query_returnsResult_select {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (one : script.statements.length = 1) (db : Database)
    (env : Env) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (clocked : statementClock env.clock 0 (.query query subqueries) = some value)
    (ready : (db.raw.connection env.counters).SelectReady value parameters query subqueries source bound)
    (listed : query.permittedOn value
      ((db.raw.connection env.counters).state.counters.view (Resolved.Statement.query query
        subqueries).counterReads)
      parameters (db.raw.connection env.counters).state.database subqueries = none)
    (property : Bags.Ranked (List Value) → Prop) :
    (db.run (Belay.Sqlite.query script one) env).returnsResult property ↔
      ∀ result ∈ bound.possibleResults
        ((db.raw.connection env.counters).queryContextAt value parameters query subqueries) source.rows,
        property result := by
  rw [Run.query_returnsResult_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same]
  simp only [observed]
  rw [resolvedStepOutput_select env.clock 0 _ parameters clocked ready listed]
  exact bound.returnsResult_possible _ _ property

end Belay.Sqlite
