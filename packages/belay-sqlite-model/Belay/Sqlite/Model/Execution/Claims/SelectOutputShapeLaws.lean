module

public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunAppendLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.Frame.TwoStateLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The output of a statement that SQLite refuses to prepare (ADR 0017, S4): a statement that
resolution turns into a prepare error, such as a query of a table that does not exist, gives the
output {name}`Belay.Sqlite.Model.Output.error` with the code of the prepare error, with any clock, at any
index, on any connection and with any values. -/

namespace Belay.Sqlite.Model

/-- For every state, position, prepare error and database, the failure of a prepare error halts
with that error: the error is no rollback failure, and an open transaction keeps the error as
the pending one. Proof sketch: unfold {name}`SqlState.failed` and {name}`SqlState.finish`, and
split on the snapshot. -/
theorem SqlState.haltError_failed_prepare (state : SqlState) (position : Nat) (error : PrepareError) (database : Database) :
    haltError (.halt (state.failed position (.prepare error) database)) = some (.prepare error) := by
  unfold SqlState.failed SqlState.finish
  cases state.snapshot <;> simp [haltError]

/-- For every clock, index, connection, values and prepare error, the output of the step of the
statement that SQLite refuses to prepare is the error output with the code of the prepare error.
Proof sketch: the statement reads no clock and no counter and is ready, so the output is
{name}`Output.ofStep`, which maps the halt with the prepare error
({name}`SqlState.haltError_failed_prepare`) to that output. -/
theorem resolvedStepOutput_prepareError (clock : Option Clock) (index : Nat) (connection : Connection) (parameters : List Value)
    (error : PrepareError) :
    resolvedStepOutput clock index connection parameters (.prepareError error) =
      .error (ExecutionError.prepare error).primaryCode := by
  have halted : haltError (advanceRun index (.prepareError error) connection.state
      (connection.state.statementRun 0 parameters (.prepareError error))) = some (.prepare error) := by
    simp [advanceRun, advanceWith, SqlState.statementRun, runStatement, SqlState.publish, SqlTransition.counted, step]
    exact SqlState.haltError_failed_prepare _ _ _ _
  have clocked : statementClock clock index (.prepareError error) = some 0 := by
    simp [statementClock, Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_prepareError]
  have known : connection.state.counters.firstUnknown (Resolved.Statement.prepareError error).counterReads = none := by
    simp [Resolved.Statement.counterReads_prepareError]
  have ready : (connection.state.statementRun 0 parameters (.prepareError error)).ready = true := by
    simp [SqlState.statementRun, runStatement, known]
  unfold resolvedStepOutput
  rw [clocked]
  simp only [known, ready]
  simp [Output.ofStep, halted]

/-! The shape of the output of a SELECT step (ADR 0027, D2): a SELECT step that continues gives
rows, an error, a choice of at least two results, or one permitted result. It never gives
{name}`Belay.Sqlite.Model.Output.done` or an empty choice, so a successful-result observation of a SELECT is never true without a result. -/

/-- For every list of results, {name}`Output.ofResults` of it is rows, a choice of at least two
results, or {name}`Output.unmodeled`. Proof sketch: {name}`Output.ofResults_listed`, by the
shape of the listed results. -/
theorem Output.ofResults_shape (rs : List (Bags.Ranked (List Value))) :
    (∃ rows, Output.ofResults rs = .rows rows) ∨ (∃ reason, Output.ofResults rs = .unmodeled reason) ∨
      ∃ first second rest, Output.ofResults rs = .oneOf (first :: second :: rest) := by
  obtain ⟨listed, -, eq⟩ := Output.ofResults_listed rs
  rw [eq]
  match listed with
  | [] => exact .inr (.inl ⟨_, rfl⟩)
  | [result] => exact .inl ⟨_, rfl⟩
  | first :: second :: rest => exact .inr (.inr ⟨_, _, _, rfl⟩)

/-- For every clock value, values, query statement, state, run and transition, the output of the
statement ({name}`Output.ofStep`) is an error, {name}`Output.ofResults` of some results,
{name}`Output.unmodeled`, or {name}`Output.permitted` of some result. Proof sketch: by the cases
of {name}`Output.ofStep`. -/
theorem Output.ofStep_query_shape (value : Int) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) (state : SqlState) (run : StatementRun) (transition : SqlTransition) :
    (∃ code, Output.ofStep value parameters (.query query subqueries) state run transition = .error code) ∨
    (∃ results, Output.ofStep value parameters (.query query subqueries) state run transition = .ofResults results) ∨
    (∃ reason, Output.ofStep value parameters (.query query subqueries) state run transition =
      .unmodeled reason) ∨
    (∃ sample, Output.ofStep value parameters (.query query subqueries) state run transition =
      .permitted sample) := by
  unfold Output.ofStep
  split
  · exact .inr (.inr (.inl ⟨_, rfl⟩))
  all_goals first | exact .inl ⟨_, rfl⟩ | skip
  dsimp only
  split
  · exact .inr (.inr (.inr ⟨_, rfl⟩))
  split
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, rfl⟩))

/-- For every state, index, values and prepare error, the transition of the prepare error halts
with it, whatever the clock value. Proof sketch: as in {name}`resolvedStepOutput_prepareError`,
unfold the run and use {name}`SqlState.haltError_failed_prepare`. -/
theorem advanceRun_prepareError_halts (state : SqlState) (index : Nat) (value : Int) (parameters : List Value)
    (error : PrepareError) :
    haltError (advanceRun index (.prepareError error) state (state.statementRun value parameters (.prepareError error))) =
      some (.prepare error) := by
  simp [advanceRun, advanceWith, SqlState.statementRun, runStatement, SqlState.publish, SqlTransition.counted, step]
  exact SqlState.haltError_failed_prepare _ _ _ _

/-- For every resolve context, clock, index, connection and SELECT statement with its values: if
the step continues with the output {lit}`output`, then {lit}`output` is one of

* {name}`Output.rows` of some rows;
* {name}`Output.error` of some code;
* {name}`Output.oneOf` of a list of at least two results;
* {name}`Output.permitted` of some result.

So the output of a SELECT is never {name}`Output.done`, {name}`Output.unmodeled` or an empty or
one-element choice. Proof sketch: the step comes from a resolution to a query or a prepare error
({name}`runScriptStep_ran`, {name}`resolveStatement_select_shape`); a prepare error halts
({name}`advanceRun_prepareError_halts`); a query gives an error, unmodeled, or
{name}`Output.ofResults` ({name}`Output.ofResults_shape`) or a permitted result, and a continued
output is not unmodeled ({name}`runScriptStep_continued`). -/
theorem runScriptStep_select_output {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {columns source joins filter groupBy orderBy limit offset subqueries having
      distinct compound parameters output} {others : List StatementExecution}
    (step : runScriptStep context clock index connection
      (.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound)
      parameters = .continued output next others) :
    (∃ rows, output = .rows rows) ∨ (∃ code, output = .error code) ∨
      (∃ first second rest, output = .oneOf (first :: second :: rest)) ∨
      ∃ sample, output = .permitted sample := by
  have ends := (runScriptStep_continued step).2
  obtain ⟨resolved, after, value, found, -, -, -, rfl, -⟩ := runScriptStep_ran step
  obtain ⟨-, -, shape⟩ := resolveStatement_select_shape found
  rcases shape with ⟨query, subs, rfl⟩ | ⟨error, rfl⟩
  · rcases Output.ofStep_query_shape value parameters query subs connection.state
      (connection.state.statementRun value parameters (.query query subs))
      (advanceRun index (.query query subs) connection.state (connection.state.statementRun value parameters (.query query subs)))
      with ⟨code, same⟩ | ⟨results, same⟩ | ⟨reason, same⟩ | ⟨sample, same⟩
    · exact .inr (.inl ⟨code, same⟩)
    · rw [same] at ends ⊢
      rcases Output.ofResults_shape results with ⟨rows, shape⟩ | ⟨reason, shape⟩ | ⟨first, second, rest, shape⟩
      · exact .inl ⟨rows, shape⟩
      · simp [shape, Output.endsRun] at ends
      · exact .inr (.inr (.inl ⟨first, second, rest, shape⟩))
    · simp [same, Output.endsRun] at ends
    · exact .inr (.inr (.inr ⟨sample, same⟩))
  · unfold Output.ofStep
    rw [advanceRun_prepareError_halts]
    exact .inr (.inl ⟨_, rfl⟩)

/-- No clock, parameters, resolved statement, pre-state, run, transition or initial
database can produce an empty choice through {name}`Output.ofStep`.
Proof sketch: only query results can produce choices. Apply
{name}`Output.ofResults_shape` to the listed results. -/
theorem Output.ofStep_ne_empty (clock : Int) (parameters : List Value) (stmt : Resolved.Statement)
    (before : SqlState) (run : StatementRun) (transition : SqlTransition) (initial : Option Database) :
    Output.ofStep clock parameters stmt before run transition initial ≠ .oneOf [] := by
  have listed (rs : List (Bags.Ranked (List Value))) : Output.ofResults rs ≠ .oneOf [] := by
    rcases Output.ofResults_shape rs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h]
  unfold Output.ofStep
  split <;> try (intro h; contradiction)
  split
  · split
    · exact nofun
    · split
      · exact listed _
      · exact nofun
  all_goals
    split
    · split <;> exact nofun
    · exact nofun

end Belay.Sqlite.Model
