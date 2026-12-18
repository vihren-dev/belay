import Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws
import Belay.Sqlite.Model.Expressions.BoundContextLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Programs.StatementRunLaws.ForeignKeyPragmaQuery
import Belay.Sqlite.Model.Execution.Claims.CounterexampleOutputResultsLaws

set_option doc.verso true

/-! Foreign-key pragma row generation connected to the query statement that executes it.
Preparation remains a separate condition; empty generated rows do not establish compatible
parent schemas. -/

namespace Belay.Sqlite.Model

/-- For every connection, table choice, statement index and values, the prepared foreign-key
pragma returns exactly one empty row result if and only if its generated rows are empty.
An error or model restriction never satisfies either side. Proof sketch: the no-row law above,
then the canonical query output collapses empty alternatives to one empty result. -/
theorem resolvedStepOutput_keyCheck_empty (index : Nat) (connection : Connection)
    (parameters : List Value) (table : Option Nat) :
    resolvedStepOutput none index connection parameters (keyCheckQuery table) = .rows [] ↔
      (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some [] := by
  constructor
  · intro empty
    apply (resolvedStepOutput_keyCheck_hasNoRows
        (permits := fun _ => False) index connection parameters table).mp
    rw [empty]
    rfl
  · intro generated
    have calm := keyCheckQuery_calm table
    have source := keyCheckQuery_source (Resolved.EvalContext.bound parameters)
      connection.state.database table [] generated
    change resolvedStepOutput none index connection parameters
      (.query (pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames) []) = .rows []
    rw [resolvedStepOutput_calm_unordered none index connection parameters calm rfl rfl rfl
      rfl rfl rfl source (by simp) rfl rfl (Resolved.Query.permittedOn_of_plain rfl rfl),
      Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
    rfl

end Belay.Sqlite.Model
