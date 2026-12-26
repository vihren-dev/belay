module

import Belay.Sqlite.Model.Mutation.Writes.InsertConsumerLaws
public import Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.System

import Belay.Sqlite.Model.Catalog.SchemaLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Expressions.StructureLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Expressions.ExprEval

import Belay.Sqlite.Model.Mutation.Writes.InsertProductionLaws
import all Belay.Sqlite.Model.Mutation.Writes.AutomaticKeys
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
import all Belay.Sqlite.Model.Mutation.Writes.RowEngine

import all Belay.Sqlite.Model.Mutation.Writes.RecordTransfer

public section

set_option doc.verso true

/-! Each execution keeps its own connection and file images. -/

namespace Belay.Sqlite.Model.SqliteSystem

/-- After an update the selected handle contains the supplied successor.
Proof sketch: the lookup finds the new head of the handle list. -/
theorem connection_update (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection) :
    (s.update id h next).connection id = some next := by
  cases next with
  | mk state foreign recursive =>
    cases state with
    | mk db saved clock counters =>
      cases saved <;> simp [update, connection, SqliteHandle.current, SqliteHandle.withAccess,
        SqliteHandle.withMain] <;> split <;> simp

/-- A statement successor preserves every other committed file. This also applies to a
private memory connection, which has no file. Proof sketch: the update either keeps the
file list or replaces just the key of the selected handle. -/
theorem independent (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection)
    (file : String) (different : h.file ≠ some file) :
    (s.update id h next).committed file = s.committed file := by
  unfold update
  split
  · rename_i key found _
    have ne : key ≠ file := fun eq => different (found.trans (congrArg some eq))
    have distinct : (file == key) = false := by simp [Ne.symm ne]
    simp only [store, committed]
    induction s.files with
    | nil => simp [List.lookup, distinct]
    | cons hd tail ih =>
      by_cases same : hd.1 = key
      · simp [List.lookup, same, distinct] at ih ⊢
        exact ih
      · simp [List.lookup, same, distinct] at ih ⊢
        rw [ih]
  · rfl

/-- An update that leaves the transaction open preserves all committed images.
Proof sketch: the saved image prevents publication. -/
theorem pending_private (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection)
    (pending : next.state.snapshot.isSome) : (s.update id h next).files = s.files := by
  unfold update
  split
  · simp_all
  · rfl

/-- Reading back the selected connection after lifting a step gives the original
execution list. Proof sketch: each update puts its successor at the head. -/
theorem lift_project (s : SqliteSystem) (id : Int) (h : SqliteHandle) (step : RunStep) :
    ((SystemStep.lift (s.update id h) step).executions.map
      fun x => (x.output, x.next.connection id)) =
    (step.executions.map fun x => (x.output, some x.next)) := by
  cases step <;>
    simp [SystemStep.lift, SystemStep.executions, RunStep.executions, Function.comp_def, connection_update]

/-- For a live handle without competing locks, projecting every system successor to its output and connection
gives exactly the single-connection executions, in order. An unsupported step contributes
no executions on either side. Proof sketch: expand the lift and read back each successor. -/
theorem run_project (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (live : s.handles.lookup id = some h) (free : s.locks id h = [])
    (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (statement : Syntax.Statement) (parameters : List Value) :
    ((s.run id context clock index statement parameters).executions.map
      fun x => (x.output, x.next.connection id)) =
    ((runScriptStep context clock index h.current statement parameters).executions.map
      fun x => (x.output, some x.next)) := by
  simp only [run, live, runScriptStep, runScriptStepWith]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [dispatch, free, journal, lift_project]

/-- For an empty target, the supported UPDATE has the same computation at
all clock values. Proof sketch: the filter passes the check on the empty
row, and both the scan and the stored row list are empty. -/
private theorem update_empty (state : SqlState) (params : List Value) (x y : Int)
    (target : Nat) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (safe : emptyWrite state.database (.update target assignments filter [] [] none)) :
    state.statementRun x params (.update target assignments filter [] [] none) =
      state.statementRun y params (.update target assignments filter [] [] none) := by
  cases present : state.database.table target with
  | none => simp [emptyWrite, present] at safe
  | some table =>
    simp [emptyWrite, present, List.all_eq_true] at safe
    obtain ⟨empty, quiet⟩ := safe
    have checks (ctx : Resolved.EvalContext) :
        Resolved.anyMayFail ctx [[]] filter.toList = false := by
      apply Resolved.anyMayFail_of_safe
      intro row e member
      have ok := quiet e (by simpa using member)
      simp [Resolved.Expr.mayFailOn, Resolved.Expr.fault_without_subqueries ctx row e ok.1.2 ok.2]
    have scan : table.scanRows = [] := by
      simpa [empty] using table.scanRows_perm.length_eq
    have noRows (ctx : Resolved.EvalContext) (es : List Resolved.Expr) :
        Resolved.anyMayFail ctx [] es = false := by rfl
    cases alias : table.shape.rowidAlias <;>
      simp only [SqlState.statementRun, runStatement, present, LiteralData.updated, updateOutcome,
        LiteralData.updateMismatch, alias, scan, empty, List.filter_nil, List.map_nil, List.any_nil,
        Bool.and_false, updateJsonReady, checks, noRows, Option.map_none]

/-- For an empty production no cell or row action can read the clock.
Proof sketch: reduce the empty list of upsert steps and the empty work
list. Sequence maintenance uses the same initial state in both runs. -/
private theorem outcome_empty (db : Database) (target : Nat) (t : Table)
    (cells : List Resolved.SourceCell) (algorithm : Option ConflictAlgorithm)
    (rules : Option Resolved.WriteRules) (plain : Bool) (x y : Int)
    (a b : Resolved.EvalContext) :
    insertSelectOutcome x a db target t cells [] algorithm rules plain ⟨[], none⟩ =
      insertSelectOutcome y b db target t cells [] algorithm rules plain ⟨[], none⟩ := by
  cases rules <;>
    simp only [insertSelectOutcome, LiteralData.insertStream_eq, insertSelectRows, List.map_nil, LiteralData.upsertSteps,
      Option.map_none, Option.map_some, insertKeys, rowsKeys, automaticWork, indirectRewriteRisk, Resolved.WriteRules.frame,
      runRows, runFocused, ↓reduceIte, runLocalRows, List.foldlM_nil]

/-- Every certified INSERT SELECT gives the same computation at all clock
values. Proof sketch: each scan gives just the empty production, so neither
the projections nor the row actions contribute a time. The fixed cells
have no expressions for the readiness check. -/
private theorem insert_empty (state : SqlState) (params : List Value) (x y : Int)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (alg : Option ConflictAlgorithm) (subs : List Resolved.Query) (rules : Option Resolved.WriteRules)
    (safe : emptyWrite state.database (.insertSelect target cells q [] [] alg subs rules)) :
    state.statementRun x params (.insertSelect target cells q [] [] alg subs rules) =
      state.statementRun y params (.insertSelect target cells q [] [] alg subs rules) := by
  simp only [emptyWrite, Bool.and_eq_true, List.isEmpty_iff] at safe
  obtain ⟨⟨⟨scan, nested⟩, _⟩, fixed⟩ := safe
  have ready (ctx : Resolved.EvalContext) :
      Resolved.cellsReady ctx [Resolved.fixedCells cells] = true := by
    simp only [Resolved.cellsReady, List.flatten_cons, List.flatten_nil, List.append_nil, fixed]
    rfl
  cases present : state.database.table target with
  | none => simp only [SqlState.statementRun, runStatement, insertSelectRun, present]
  | some t =>
    have ordinary : recordTransfer target cells q alg rules state.database state.database t = .ordinary := by
      simp [recordTransfer, scan]
    have same := outcome_empty state.database target t (RecordTransfer.ordinary.cells cells) alg rules subs.isEmpty x y
      (Resolved.statementContext x (state.counters.view
        (Resolved.Statement.insertSelect target cells q [] [] alg subs rules).counterReads) params state.database subs)
      (Resolved.statementContext y (state.counters.view
        (Resolved.Statement.insertSelect target cells q [] [] alg subs rules).counterReads) params state.database subs)
    simp only [SqlState.statementRun, runStatement, insertSelectRun, present, ordinary, RecordTransfer.productions,
      Resolved.Query.productions_empty state.database q subs scan nested, List.map_nil, ready, same]

/-- Every certified write has the same computation and observations at all
clock values. Proof sketch: apply the empty write calculation. With no
RETURNING list, outputs depend only on the transition and counters. -/
private theorem empty_independent (state : SqlState) (params : List Value) (x y : Int)
    (stmt : Resolved.Statement) (safe : emptyWrite state.database stmt) :
    state.statementRun x params stmt = state.statementRun y params stmt ∧
    ∀ run transition, Output.ofStep x params stmt state run transition =
      Output.ofStep y params stmt state run transition := by
  unfold emptyWrite at safe
  split at safe
  · exact ⟨update_empty state params x y _ _ _ safe, fun _ _ => by
      simp only [Output.ofStep, statementOutput, returnedRows, List.isEmpty_nil, ite_true]⟩
  · exact ⟨insert_empty state params x y _ _ _ _ _ _ safe, fun _ _ => by
      simp only [Output.ofStep, statementOutput, returnedRows, List.isEmpty_nil, ite_true]⟩
  · contradiction

/-- If {name}`canOmitClock` holds, {name}`runRecorded` with no clock gives the
same system step as {name}`run` with any supplied clock. This includes outputs,
all alternative executions, handle state, counters and file images.
Proof sketch: resolve the statement on the selected handle. The certified write
has the same computation and outputs at both times, so dispatch makes the
same decision even in the presence of locks. -/
theorem runRecorded_clock_independent (s : SqliteSystem) (id : Int) (context : ResolveContext)
    (index : Nat) (sql : Syntax.Statement) (params : List Value) (clock : Clock)
    (safe : s.canOmitClock id context sql) :
    s.runRecorded id context none index sql params = s.run id context (some clock) index sql params := by
  simp only [runRecorded, Option.isNone_none, safe, Bool.and_self, ite_true]
  unfold canOmitClock at safe
  have safe := (Bool.and_eq_true _ _ |>.mp safe).2
  cases live : s.handles.lookup id with
  | none => simp [live] at safe
  | some h =>
    cases found : resolveStatement context h.current.resolveState sql with
    | error err => simp [live, found, Except.toOption] at safe
    | ok pair =>
      obtain ⟨stmt, after⟩ := pair
      simp [live, found, Except.toOption] at safe
      obtain ⟨same, observe⟩ := empty_independent h.current.state params 0 (clock index) stmt safe.2
      simp only [run, live, runScriptStepWith, found, statementClock, safe.1, ite_true,
        Option.map_some, same, dispatch, ranScriptStep, StatementExecution.ofAlternatives, StatementExecution.traceAlternative,
        StatementExecution.ofRun, observe]

end Belay.Sqlite.Model.SqliteSystem
