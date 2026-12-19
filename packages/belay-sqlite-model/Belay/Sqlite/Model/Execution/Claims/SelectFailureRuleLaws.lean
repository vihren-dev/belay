module

public import Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.StatementOutput
import Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectRunRuleLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput

public section

set_option doc.verso true

/-! The failure rule of a SELECT (ADR 0027, D5): a query statement that the model describes and
whose run certainly fails ({lit}`Query.mustFail`) outputs the error of a failing function. It is
the error counterpart of the execution rule: the readiness premises stay, but the run has the
fault {lit}`Fault.must` in place of no fault. A call such as {lit}`abs(-9223372036854775808)`,
whose argument is known, fails in this way. -/

namespace Belay.Sqlite.Model

/-- Failure rule: for every clock, index, connection, values and query statement that is no
compound and that the step runs at a clock value ({name}`statementClock`), with known counters,
source rows {lit}`source` and a window that binds to the query {lit}`bound`: when no nested
subquery has a fallible call ({name}`Resolved.subqueriesPlain`), the source does not possibly fail,
no aggregate of {lit}`bound` over the source rows overflows in any arrangement of the rows
({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`), and {lit}`bound`
certainly fails ({name}`Resolved.Query.mustFail`), and each linked reader keeps the raw answer,
the output of the step
({name}`resolvedStepOutput`) is the error of a failing function. Whether {lit}`bound` also possibly
fails does not matter. Proof sketch: {name}`Resolved.Query.run_single` gives the fault
{lean}`Resolved.Fault.must` and no overflow ({name}`Resolved.Query.fails_of_overflowOutcome`), so
the readiness check gives the error and the model describes the statement, and
{name}`Resolved.Query.outputOn_function` gives the error. -/
theorem resolvedStepOutput_select_mustFail (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (single : query.compound = none)
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (noOverflow : bound.overflowOutcome (connection.queryContextAt value parameters query
      subqueries)
      source.rows = some false)
    (mustFail : bound.mustFail (connection.queryContextAt value parameters query subqueries)
      source.rows = true)
    (reader : ∀ p, query.readerRoot? subqueries
        (connection.queryContextAt value parameters query subqueries) = some p →
      p.answer (connection.queryContextAt value parameters query subqueries)
        connection.state.database none (query.runOn value
          (connection.state.counters.view
            (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries) = none := by
      intro p h
      contradiction) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      .error ExecutionError.functionError.primaryCode := by
  have noSources : bound.sources = [] := by
    exact Resolved.Query.sources_nil_of_mustFail mustFail
  obtain ⟨_, _, shape⟩ := Resolved.Query.bindWindow_some parameters query bound window
  have empty : query.sources = [] := by simpa [shape] using noSources
  have run := Resolved.Query.run_single (connection.queryContextAt value parameters query subqueries) query source.rows
    single (by simpa using window)
  have overflow : bound.fails (connection.queryContextAt value parameters query subqueries)
    source.rows = false :=
    Resolved.Query.fails_of_overflowOutcome noOverflow
      (Resolved.BlockCertificate.arrangesGroups_of_valid
        (Resolved.BlockCertificate.valid_default
          (connection.queryContextAt value parameters query subqueries) bound source.rows))
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  have overflowOn : query.overflowOn (connection.queryContextAt value parameters query subqueries)
      source.rows = some false := by
    rw [Resolved.Query.overflowOn_of_bound (bound := bound) _ single (by simpa using window)]
    exact noOverflow
  have branch : query.nestedAnswer subqueries (connection.queryContextAt value parameters query
      subqueries) connection.state.database none (query.runOn value
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none := by
    exact Resolved.Query.nestedAnswer_sourceFree empty single plain reader
  rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked known]
  have described : query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries = true := by
    simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
    simp only [Resolved.Query.runOn_eq]
    rw [found]
    simp [plain, Resolved.Query.readinessWith_eq, sourceNone, run, mustFail, overflowOn,
      Resolved.Query.refusesDistinct_eq]
  simp only [described, ite_true]
  exact Resolved.Query.outputOn_function query value _ parameters connection.state.database
    subqueries source branch found
    (by rw [run]) (by rw [run]; exact overflow) (by rw [run]; simp [mustFail])

end Belay.Sqlite.Model
