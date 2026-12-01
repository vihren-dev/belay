import Belay.Sqlite.Programs.Scripts.RunResultSteps

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every script of one statement with its values, database, environment, property {lit}`Q`
of a result and property {lit}`E` of a result code: when the output on the new connection equals the output of a query
statement, the named query has a clock value at index zero with known counters and source
rows {lit}`source`, and a nested subquery has a fallible call, or the readiness check
({name}`Resolved.Query.readinessWith`) refuses the query on its source rows and run, or the meaning
does not cover the statement ({name}`Resolved.Query.coveredWith`) and refuses the {lit}`DISTINCT`
of the run ({name}`Resolved.Query.refusesDistinct`), then the run of
the script returns neither a result with {lit}`Q` nor an error with {lit}`E`. Proof sketch:
{name}`resolvedStepOutput_select_unready` gives an unmodeled output, which returns neither. -/
theorem Run.send_unready {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (db : Database) (env : Env) {query : Resolved.Query}
    {subqueries : List Resolved.Query} {value : Int} {source : Resolved.SourceRows}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (clocked : statementClock env.clock 0 (.query query subqueries) = some value)
    (known : (db.raw.connection env.counters).state.counters.firstUnknown
      (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
      (db.raw.connection env.counters).state.database = some source)
    (unready : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = false ∨
      query.readinessWith ((db.raw.connection env.counters).queryContextAt value parameters query
        subqueries) source
        (query.run ((db.raw.connection env.counters).queryContextAt value parameters query
          subqueries) source.rows) = .refused ∨
      query.coveredWith subqueries = false ∧
        query.refusesDistinct ((db.raw.connection env.counters).queryContextAt value parameters
          query subqueries) source.rows
          (query.run ((db.raw.connection env.counters).queryContextAt value parameters query
            subqueries) source.rows) = true)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run script env).returnsResult property ∧ ¬ (db.run script env).returnsError code := by
  have one : script.statements.length = 1 := by rw [head]; rfl
  rw [Run.send_returnsResult_iff one, Run.send_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_select_unready env.clock 0 _ parameters clocked known found unready]
  simp [Output.returnsResult, Output.returnsError]

/-- Failure rule of a run: for every script of one statement with its values, database,
environment, property {lit}`Q` of a result and property {lit}`E` of a result code: when the
step output equals the output of a query statement that is no compound on the new connection, the named query has
a clock value at index zero with known counters, source rows {lit}`source` and a window that binds to the
query {lit}`bound`, no nested subquery has a fallible call, the source does not possibly fail, and
no aggregate of {lit}`bound` over the source rows overflows in any arrangement of the rows
({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`), and {lit}`bound` certainly fails
({name}`Resolved.Query.mustFail`), then

* the run of the script returns no result with {lit}`Q`, and
* it returns an error with {lit}`E` exactly when {lit}`E` holds of the primary code of a failing
  function.

Proof sketch: {name}`resolvedStepOutput_select_mustFail` gives the error output. -/
theorem Run.send_mustFail {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (db : Database) (env : Env) {query : Resolved.Query}
    {subqueries : List Resolved.Query} {value : Int} {source : Resolved.SourceRows}
    {bound : Resolved.Query}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (single : query.compound = none)
    (clocked : statementClock env.clock 0 (.query query subqueries) = some value)
    (known : (db.raw.connection env.counters).state.counters.firstUnknown
      (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
      (db.raw.connection env.counters).state.database = some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (noOverflow : bound.overflowOutcome
      ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
        source.rows = some false)
    (mustFail : bound.mustFail ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
      source.rows = true)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run script env).returnsResult property ∧
      ((db.run script env).returnsError code ↔ code ExecutionError.functionError.primaryCode) := by
  have one : script.statements.length = 1 := by rw [head]; rfl
  rw [Run.send_returnsResult_iff one, Run.send_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_select_mustFail env.clock 0 _ parameters single clocked known found plain sourceCertain window
    noOverflow mustFail]
  simp [Output.returnsResult, Output.returnsError]

/-- Prepare-error rule: for every script of one statement with its values, proof that it has one
statement, database, environment, property {lit}`Q` of a result and property {lit}`E` of a result
code: when the step output equals the output of a prepare error on the connection of the environment, then

* the run of the program {name}`query` of the script returns no result with {lit}`Q`
  ({name}`Run.returnsResult`), and
* it returns an error with {lit}`E` ({name}`Run.returnsError`) exactly when {lit}`E` holds of the
  primary code of that prepare error ({name}`ExecutionError.primaryCode`).

The rule holds for every environment: the statement reads no clock and no counter. Proof sketch:
the assumed output equality and {name}`resolvedStepOutput_prepareError`
gives the error output. -/
theorem Run.query_prepareError {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (one : script.statements.length = 1) (db : Database)
    (env : Env) {error : PrepareError}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.prepareError error))
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run (Belay.Sqlite.query script one) env).returnsResult property ∧
      ((db.run (Belay.Sqlite.query script one) env).returnsError code ↔
        code (ExecutionError.prepare error).primaryCode) := by
  rw [Run.query_returnsResult_iff one, Run.query_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_prepareError]
  simp [Output.returnsResult, Output.returnsError]

end Belay.Sqlite
