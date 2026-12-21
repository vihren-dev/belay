module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Query.Calm.PragmaRunLaws
public import Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Query.Calm.StatementOutputLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import Belay.Sqlite.Model.Resolution.Ddl.PragmaLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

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

/-- For every connection, values and table choice, if the pragma gives rows
({lit}`rowsOn` is {lit}`some`, so exactly one table gives rows or none does), the output of the resolved
pragma is no error and no stop of the model. In plain words, a foreign-key check whose rows the model
generates has rows or none, and never fails. Proof sketch: the output is the rows of the calm query
({name}`resolvedStepOutput_calm_unordered`), which are neither an error nor a stop. -/
theorem resolvedStepOutput_keyCheck_rows (index : Nat) (connection : Connection) (parameters : List Value)
    (table : Option Nat) (rows : List (List Value))
    (found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some rows) :
    (resolvedStepOutput none index connection parameters (keyCheckQuery table)).isError = false ∧
      ∀ reason, resolvedStepOutput none index connection parameters (keyCheckQuery table) ≠ .unmodeled reason := by
  rw [resolvedStepOutput_keyCheck_bag index connection parameters table rows found]
  exact ⟨rfl, fun _ => nofun⟩

/-! Bound the number of foreign-key result blocks using the catalog, for schema-only success. -/

/-- The unqualified foreign-key check has a modeled row order for every choice of
rows when at most one checked table has a child link. Checking a named table
inspects only that position. -/
def Catalog.keyCheckOrdered (catalog : Catalog) (table : Option Nat) : Bool :=
  let positions := table.elim (List.range catalog.length) ([·])
  (positions.filter (fun p => !(childLinks catalog.foreignKeyLinks p).isEmpty)).length ≤ 1

/-- Positions with no child links contribute no output block. The number of output
blocks is at most the number of checked positions with child links. Proof sketch:
induct on the positions and bound each table's optional contribution by one. -/
private theorem keyCheck_blocks_bound (db : Database) (positions : List Nat) :
    (db.blocks positions db.keyCheckRows).length ≤
      (positions.filter (fun p => !(childLinks db.catalog.foreignKeyLinks p).isEmpty)).length := by
  induction positions with
  | nil => simp [Database.blocks_eq]
  | cons p rest ih =>
    by_cases empty : (childLinks db.catalog.foreignKeyLinks p).isEmpty = true
    · have links : childLinks db.catalog.foreignKeyLinks p = [] := List.isEmpty_iff.mp empty
      have nilRows (t : Table) : db.keyCheckRows p t = [] := Database.keyCheckRows_nil_of_noChildLinks db p t links
      cases present : db.table p <;> simpa [Database.blocks_eq, present, nilRows, empty] using ih
    · simp only [Database.blocks_eq, List.filterMap_cons] at *
      simp [empty]
      split <;> simp_all <;> omega

/-- On every database whose catalog passes {name}`Catalog.keyCheckOrdered`, the
foreign-key check returns a list of rows. A row can report a violation. Proof sketch:
the catalog bound rules out two output blocks, the only unmodeled case. -/
theorem Database.keyCheckRows_modeled {db : Database} {table : Option Nat}
    (ordered : db.catalog.keyCheckOrdered table = true) :
    ∃ rows, (Resolved.PragmaRows.foreignKeyCheck table).rowsOn db = some rows := by
  have bound := keyCheck_blocks_bound db (db.checkPositions table)
  have limit : ((db.checkPositions table).filter (fun p =>
      !(childLinks db.catalog.foreignKeyLinks p).isEmpty)).length ≤ 1 := by
    rw [Database.checkPositions_eq]
    exact of_decide_eq_true ordered
  exact Database.foreignKeyCheckRows_some_of_blocks_bound db table (Nat.le_trans bound limit)

end Belay.Sqlite.Model
