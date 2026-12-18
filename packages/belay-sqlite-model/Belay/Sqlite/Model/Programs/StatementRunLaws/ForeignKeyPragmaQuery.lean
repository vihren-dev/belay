import Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws
import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Eval.PossibleOn
import Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import Belay.Sqlite.Model.Expressions.BoundContextLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Programs.StatementRunLaws.SelectCalmRule
import Belay.Sqlite.Model.Query.Calm.ForeignKeyPragmaQueryLaws
import Belay.Sqlite.Model.Execution.Claims.OutputResultsLaws

set_option doc.verso true

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every connection, table choice, statement index and bound values, the resolved
foreign-key pragma has no rows exactly when its generated rows are the empty list. A missing
generation result is unmodeled and does not count as empty. This concerns the prepared query;
the catalog mismatch check is separate. Proof sketch: the pragma is a calm query without order or window
({name}`resolvedStepOutput_calm_unordered`); its source is exactly the generated rows, and it has no WHERE condition. -/
theorem resolvedStepOutput_keyCheck_hasNoRows (index : Nat) (connection : Connection)
    (parameters : List Value) (table : Option Nat) :
    (resolvedStepOutput none index connection parameters (keyCheckQuery table)).hasNoRows
        permits = true ↔
      (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some [] := by
  let query := pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames
  change (resolvedStepOutput none index connection parameters (.query query [])).hasNoRows
      permits = true ↔ _
  have calm := keyCheckQuery_calm table
  cases found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database with
  | none =>
    rw [resolvedStepOutput_query index connection parameters query [] calm.readsClock (calm.firstUnknown _)]
    have source : query.source (connection.queryContext parameters query []) connection.state.database = none := by
      simp [query, pragmaQuery, Resolved.Query.source, Resolved.QuerySource.join, found, List.foldlM]
    have ran : query.runOn 0 (connection.state.counters.view (Resolved.Statement.query query []).counterReads)
        parameters connection.state.database [] = none := by
      change (query.source (connection.queryContext parameters query []) connection.state.database).map _ = none
      rw [source]
      rfl
    have fallback (r) := Resolved.Query.nestedAnswer_nil query
      (connection.queryContext parameters query []) connection.state.database none r rfl
    simp only [Resolved.Query.described, Resolved.Query.readyWith, Resolved.Query.outputOn,
      fallback, dispatchedEffect, queryEffect,
      Resolved.Query.permittedOn, Resolved.Query.possibleOn, source, ran]
    split <;> simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]
  | some rows =>
    have source := keyCheckQuery_source (Resolved.EvalContext.bound parameters) connection.state.database table rows found
    rw [resolvedStepOutput_calm_unordered none index connection parameters calm rfl rfl rfl rfl rfl rfl source
      (by simp) rfl rfl (Resolved.Query.permittedOn_of_plain rfl rfl),
      Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
    simp [pragmaQuery, Resolved.filtered, List.eq_nil_iff_forall_not_mem]

/-- For every clock, index, connection, values and table choice, the foreign-key pragma
has the same resolved output as a run without a clock. It reads no clock expression.
Proof sketch: the clock guard therefore supplies 0 in both executions. -/
theorem resolvedStepOutput_keyCheck_clock (clock : Option Clock) (index : Nat)
    (connection : Connection) (parameters : List Value) (table : Option Nat) :
    resolvedStepOutput clock index connection parameters (keyCheckQuery table) =
      resolvedStepOutput none index connection parameters (keyCheckQuery table) := by
  simp only [resolvedStepOutput, statementClock, (keyCheckQuery_calm table).readsClock,
    Bool.false_eq_true, ite_false]

end Belay.Sqlite.Model
