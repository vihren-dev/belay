module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Resolution.Ddl.TriggerStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.CatalogChangeRulesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.CreateObjectRulesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! CREATE TRIGGER as one step of a script (ADR 0017, S6). Registering a trigger changes the catalog
and the storage slots and nothing else: no trigger body runs. The module gives the connection that a
successful step reaches. -/

namespace Belay.Sqlite.Model

/-- For every connection, trigger name, trigger and error-free step of CREATE TRIGGER without IF NOT
EXISTS that continues: the next connection is the connection with the catalog that holds the trigger, an
empty storage slot appended, and some counters. In plain words, the rows of every table stay, and the
trigger may have any written body, because registration does not execute it. Clock, snapshot and both
settings stay. Proof sketch: success excludes preparation errors and the failure of the storage
alignment, leaving the single append effect. -/
theorem createTrigger_step {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {parameters : List Value} {output : Output} {others : List StatementExecution}
    (name : Identifier) (trigger : CatalogTrigger)
    (step : runScriptStep context clock index connection
      (.createTrigger name false trigger.time trigger.event trigger.table trigger.condition trigger.body)
      parameters = .continued output next others)
    (noError : output.isError = false) :
    ∃ counters, next = { connection with state := { connection.state with
      database := { catalog := connection.state.database.catalog.createTrigger name trigger,
                    rows := connection.state.database.rows ++ [[]] },
      counters } } := by
  obtain ⟨resolved, after, _, resolution, _⟩ := runScriptStep_ran step
  have body := resolution
  simp only [resolveStatement_createTrigger, ResolveState.withCatalog_eq, Except.map] at body
  split at body
  · cases body
  · rename_i pair bodyOk
    obtain ⟨resolvedBody, catalog⟩ := pair
    cases body
    rcases createTrigger_resolution_cases bodyOk with ⟨error, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [runScriptStep_prepareError_eq resolution] at step
      cases step
      cases noError
    · rw [runScriptStep_createTrigger_eq resolution] at step
      dsimp only at step
      split at step
      · cases step
        rw [Database.appendTrigger_eq]
        exact ⟨_, rfl⟩
      · cases step

end Belay.Sqlite.Model
