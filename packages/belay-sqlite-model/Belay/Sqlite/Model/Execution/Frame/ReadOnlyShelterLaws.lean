module

public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Frame.ConnectionShelterLaws
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Resolution.Select.SelectStatementLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.ConnectionShelterLaws
import all Belay.Sqlite.Model.Execution.Frame.PlainWriteFrameLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-!
What one read-only statement of the model leaves unchanged (ADR 0017, S6). A query, or a statement that
SQLite refuses with a prepare error, writes no row and counts no change. A step of it, whether it gives
rows or an error, ends at the connection where it began. A frame claim about a program with reads then
needs no reasoning about the reads.
-/

namespace Belay.Sqlite.Model

/-- For every query or prepare error, clock value, counters, parameters and database: the effect of its run is
the database itself, or an error with a reason that excludes {name}`ExecutionError.constraintFail`,
{name}`ExecutionError.constraintRollback` and {name}`ExecutionError.databaseFull`. Proof sketch: a query's effect is {name}`queryEffect`, which
gives the database or one of three query errors; a prepare error gives its own error. -/
theorem runStatement_readOnly_effect {statement : Resolved.Statement}
    (readOnly : (∃ query subqueries, statement = .query query subqueries) ∨ ∃ error, statement = .prepareError error)
    (clock : Int) (counters : Counters) (parameters : List Value) (database : Database) :
    (∀ after, (runStatement clock counters parameters statement database).effect = .ok after → after = database) ∧
    (∀ reason reached, (runStatement clock counters parameters statement database).effect = .error (reason, reached) →
      reason ≠ .constraintFail ∧ reason ≠ .constraintRollback ∧ reason ≠ .databaseFull) := by
  rcases readOnly with ⟨query, subqueries, rfl⟩ | ⟨error, rfl⟩
  · simp only [runStatement, dispatchedEffect, queryEffect]
    repeat' split
    all_goals simp
  · simp [runStatement, step]

/-- For every connection, statement that resolves to a query or a prepare error, and step that continues:
the step has no other execution than the model's own, and the next connection is the connection. In plain
words, a read-only statement changes nothing, also when it fails, and also not the counters: a query
counts no change. Proof sketch: as {name}`runScriptStep_plainWrite_frame`, with
{name}`runStatement_readOnly_effect` for the effect; the run of a read-only statement has no counts, so
{name}`Counters.apply_default` leaves the counters. -/
theorem runScriptStep_readOnly_keeps {context : ResolveContext}
    {clock : Option Clock} {index : Nat} {connection next : Connection}
    {statement : Syntax.Statement} {parameters : List Value} {output : Output} {others : List StatementExecution}
    {resolved : Resolved.Statement} {after : ResolveState}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (readOnly : (∃ query subqueries, resolved = .query query subqueries) ∨ ∃ error, resolved = .prepareError error)
    (step : runScriptStep context clock index connection statement parameters = .continued output next others) :
    others = [] ∧ next = connection := by
  obtain ⟨resolved', after', value, same, -, -, -, -, -, nextEq, -⟩ := runScriptStep_continued_spec step
  rw [found] at same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj same)
  have single : resolved.fromQuery = false := by
    rcases readOnly with ⟨query, subqueries, rfl⟩ | ⟨error, rfl⟩ <;> simp [Resolved.Statement.fromQuery_eq]
  have ordinary : resolved.isControl = false := by
    rcases readOnly with ⟨query, subqueries, rfl⟩ | ⟨error, rfl⟩ <;> simp [Resolved.Statement.isControl_eq]
  have afterEq := (resolveStatement_certificate context _ _ _ _ found).after
  rw [ResolveState.after_of_isControl _ ordinary] at afterEq
  obtain ⟨okFrame, errorFrame⟩ := runStatement_readOnly_effect readOnly value
    (connection.state.counters.view resolved.counterReads) parameters connection.state.database
  have noCounts : (connection.state.statementRun value parameters resolved).counts = {} := by
    rcases readOnly with ⟨query, subqueries, rfl⟩ | ⟨error, rfl⟩ <;> rfl
  have foreignKeys : after.foreignKeys = connection.foreignKeys := by rw [afterEq]; rfl
  have recursiveTriggers : after.recursiveTriggers = connection.recursiveTriggers := by rw [afterEq]; rfl
  rw [nextEq, advanceRun_ordinary index resolved connection.state _ ordinary]
  obtain ⟨database, same, equal⟩ := afterStep_frame connection after index (connection.state.statementRun value parameters resolved)
    (fun database => database = connection.state.database) rfl foreignKeys recursiveTriggers okFrame errorFrame
  rw [equal, noCounts, same, Counters.apply_default]
  exact ⟨runScriptStep_others step found single, rfl⟩

/-! The output of an ordinary statement without a halt cannot report an error. -/

/-- For every clock, parameters, statement that is not a query, state, run, transition and initial
database: if the transition does not halt, the output of the step is not an error. Proof sketch: unfold the
output; without a halt it is the output of a query, which the premise excludes, or rows, a count of changes
or a stop of the model, and none of them is an error. -/
theorem Output.ofStep_isError_of_noHalt (clock : Int) (parameters : List Value) (statement : Resolved.Statement)
    (before : SqlState) (run : StatementRun) (transition : SqlTransition) (initial : Option Database)
    (notQuery : ∀ query subqueries, statement ≠ .query query subqueries) (calm : haltError transition = none) :
    (Output.ofStep clock parameters statement before run transition initial).isError = false := by
  unfold Output.ofStep
  simp only [calm]
  split
  all_goals first
    | (exfalso; exact notQuery _ _ rfl)
    | (exfalso; exact notQuery _ _ (by assumption))
    | (split <;> (try split) <;> rfl)

/-! A continuing SELECT preserves its connection and has no further execution,
including when its output is a modeled error. -/

/-- For every connection and every SELECT statement: if the step continues, with any output, the next
connection is the connection and there is no other execution. In plain words, a SELECT changes nothing, also
when it gives an error. Proof sketch: the step comes from a successful resolution of the SELECT
({name}`runScriptStep_ran`), which is a query or a prepare error ({name}`resolveStatement_select_shape`), and
{name}`runScriptStep_readOnly_keeps` treats both. -/
theorem runScriptStep_select_keeps {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {columns source joins filter groupBy orderBy limit offset subqueries having
      distinct compound parameters output} {others : List StatementExecution}
    (step : runScriptStep context clock index connection
      (.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound)
      parameters = .continued output next others) :
    others = [] ∧ next = connection := by
  obtain ⟨resolved, after, value, original, -⟩ := runScriptStep_ran step
  obtain ⟨_, _, shape⟩ := resolveStatement_select_shape original
  exact runScriptStep_readOnly_keeps original shape step

/-!
What plain writes of other tables and reads leave unchanged (ADR 0017, S6). A plain write changes the rows of
its target table and nothing else that a resolution reads. A read changes no row. So a statement that resolves
to a plain write of another table, or to a read, keeps the catalog, the table at a position, the snapshot of an
open transaction and the settings of the connection. The rule needs only the resolution of the statement, not
the engine. Statements with trigger and foreign-key rules, and statements that change the catalog, are outside
the rule: they can write a second table, and a claim about them needs a premise of its own.
-/

/-- For every position, connection, statement and step that continues, if the statement resolves to a resolved
statement that is sheltered from the position, then the step has no other execution than the model's own and
its connection has the same shelter. In plain words, such a statement does not change the catalog, the table at
the position, the snapshot or the settings, also when it fails. Proof sketch:
{name}`runScriptStep_plainWrite_frame` gives the database as the database of the connection or with the rows of
another table replaced, which leaves the table at the position unchanged ({name}`Database.table_setRows_other`);
{name}`runScriptStep_readOnly_keeps` gives the connection itself for a read. -/
theorem Connection.shelter_step {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {output : Output} {others : List StatementExecution} {position : Nat}
    {resolved : Resolved.Statement} {after : ResolveState}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (sheltered : resolved.ShelteredFrom position)
    (step : runScriptStep context clock index connection statement parameters = .continued output next others) :
    others = [] ∧ next.shelter position = connection.shelter position := by
  rcases sheltered with ⟨target, plain, distinct⟩ | readOnly
  · obtain ⟨nothing, snapshot, foreignKeys, recursiveTriggers, database⟩ :=
      runScriptStep_plainWrite_frame found plain step
    refine ⟨nothing, ?_⟩
    simp only [Connection.shelter, snapshot, foreignKeys, recursiveTriggers]
    rcases database with same | ⟨rows, same⟩
    · rw [same]
    · rw [same, Database.table_setRows_other _ _ (Ne.symm distinct), Database.setRows_catalog]
  · obtain ⟨nothing, same⟩ := runScriptStep_readOnly_keeps found (by
      rcases readOnly with ⟨query, subqueries, same⟩ | ⟨error, same⟩
      · exact Or.inl ⟨query, subqueries, same⟩
      · exact Or.inr ⟨error, same⟩) step
    rw [same]
    exact ⟨nothing, rfl⟩

end Belay.Sqlite.Model
