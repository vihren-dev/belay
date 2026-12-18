module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Calm.ForeignKeyPragmaQueryLaws
import Belay.Sqlite.Model.Query.Eval.PlainScanLaws
import Belay.Sqlite.Model.Query.Eval.PragmaAndEachSourceLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Resolution.Ddl.ForeignKeyPrepareLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementCalmLaws
import all Belay.Sqlite.Model.Execution.State.StatementClock
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- A successful foreign-key scan returns the bag of projected rows.
Proof sketch: the pragma is an unordered, unfiltered projection without aggregation. -/
theorem resolvedStepOutput_keyCheck_bag (index : Nat) (connection : Connection)
    (parameters : List Value) (table : Option Nat) (rows : List (List Value))
    (found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some rows) :
    resolvedStepOutput none index connection parameters (keyCheckQuery table) =
      Output.bag (rows.map ((pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames).rowOutput
        (Resolved.EvalContext.bound parameters))) := by
  let query := pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames
  have calm := keyCheckQuery_calm table
  rw [keyCheckQuery_eq] at calm ⊢
  have source := keyCheckQuery_source (Resolved.EvalContext.bound parameters) connection.state.database table rows found
  have plain : query.aggregate = false := by simp [query, pragmaQuery_eq]
  have single : query.compound = none := by simp [query, pragmaQuery_eq]
  have distinct : query.distinct = none := by simp [query, pragmaQuery_eq]
  have unordered : query.orderBy = [] := by simp [query, pragmaQuery_eq]
  have offset : query.offset = 0 := by simp [query, pragmaQuery_eq]
  have limit : query.limit = none := by simp [query, pragmaQuery_eq]
  rw [resolvedStepOutput_calm_unordered none index connection parameters (query := query) calm single
    (by simp [query, pragmaQuery_eq]) (by simp [query, pragmaQuery_eq]) unordered offset limit source
    (by simp) (Resolved.Query.overflowOutcome_nonaggregate plain _ _)
    (by simp [Resolved.Query.distinctRecordsCertain_of_none _ _ distinct])
    (Resolved.Query.permittedOn_of_plain plain distinct
      (Resolved.Query.nestedAnswer_nil _ _ _ _ _ (Resolved.statementContext_aggregates _ _ _ _ _ _))),
    Resolved.Query.results_plain_unordered _ single distinct plain unordered offset limit,
    Resolved.filtered_of_filter_none _ (query := query) (by simp [query, pragmaQuery_eq])]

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
  have calm := keyCheckQuery_calm table
  rw [keyCheckQuery_eq] at calm ⊢
  cases found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database with
  | none =>
    rw [resolvedStepOutput_query index connection parameters query [] calm.readsClock (calm.firstUnknown _)]
    have source : query.source (connection.queryContext parameters query []) connection.state.database = none := by
      exact Resolved.Query.source_pragma_none _ _ _ _ (pragmaQuery_sources _ _) found
    have ran : query.runOn 0 (connection.state.counters.view (Resolved.Statement.query query []).counterReads)
        parameters connection.state.database [] = none := by
      rw [Resolved.Query.runOn_eq]
      simp only [source, Option.map_none]
    have fallback (r) := Resolved.Query.nestedAnswer_nil query
      (connection.queryContext parameters query []) connection.state.database none r
      (Resolved.statementContext_aggregates _ _ _ _ _ _)
    simp only [Resolved.Query.described_eq, Resolved.Query.readyWith_eq, Resolved.Query.outputOn,
      fallback, dispatchedEffect, queryEffect,
      Resolved.Query.permittedOn_eq, Resolved.Query.possibleOn_eq, source, ran]
    split <;> simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]
  | some rows =>
    rw [← keyCheckQuery_eq, resolvedStepOutput_keyCheck_bag index connection parameters table rows found]
    simp [List.eq_nil_iff_forall_not_mem]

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
