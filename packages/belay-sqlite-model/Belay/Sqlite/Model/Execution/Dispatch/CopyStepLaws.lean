module

public import Belay.Sqlite.Model.Execution.Claims.RunHoldsStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Mutation.Writes.CopyCompatibilityLaws
public import Belay.Sqlite.Model.Mutation.Writes.CopyProductionLaws
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
public import Belay.Sqlite.Model.Query.Eval.SourceScanOrders
import Belay.Sqlite.Model.Forms.ExprAnyLaws
import all Belay.Sqlite.Model.Execution.Claims.PrepareErrorOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.CopyRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectExecutionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectRun
import all Belay.Sqlite.Model.Execution.Dispatch.PlainInsertSelectRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.UpsertRuleLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementClock
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! A script step that copies rows from one table to another, including the
connections and outputs for alternative scans. -/

namespace Belay.Sqlite.Model

/-- Consider any script step on a connection with valid current and saved databases for the
resolution profile. Its source and empty target must be present at the given positions.
The source must have a rowid alias, its definition and the target keys must pass
{name}`CatalogTable.copyCompatible` for the target definition, and every source row must
satisfy {name}`LiteralData.typesFit` for that definition. If the statement resolves to a
full-column INSERT from {name}`Resolved.Query.copyOf` as specified, with no conflict clauses,
RETURNING, subqueries or write rules, then:
* the step continues;
* its output is successful and its next database differs only at the target, which holds
  exactly the source rows in {name}`Table.scanRows` order;
* when there is one source access order, there are no further executions;
* every further execution has a successful output and the same database except for the
  target rows, which are a permutation of the source rows, including their rowids.
The clock, script index, bound parameters, result names and post-resolution state are arbitrary.
Proof sketch: reading column values needs neither clock nor counters. {name}`runStatement_copyOf`
gives the support and effect of each scan. In {name}`runScriptStep_plainInsertSelect_eq` each
successful effect installs its own database and reports its changes. -/
theorem runScriptStep_copyOf {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {c : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {s t : Nat} {source target : Table} (names : List String) {aliasPos : Nat}
    (src : c.state.database.table s = some source) (dst : c.state.database.table t = some target)
    (compatible : source.shape.copyCompatible target.shape (c.state.database.keys t target) = true)
    (alias : source.shape.rowidAlias = some aliasPos) (empty : target.rows = [])
    (valid : c.state.Holds (Database.Valid context.profile))
    (typed : ∀ row ∈ source.rows, LiteralData.typesFit target.shape row = true) :
    let cells := (List.range target.shape.columns.length).map Resolved.SourceCell.source
    let query := Resolved.Query.copyOf s source.shape.columns.length names
    let stmt := Resolved.Statement.insertSelect t cells query [] [] none [] none
    resolveStatement context c.resolveState statement = .ok (stmt, after) →
    ∃ output next others, runScriptStep context clock index c statement parameters = .continued output next others ∧
      output.isError = false ∧ next.state.database = c.state.database.setRows t source.scanRows ∧
      (Table.accessOrders c.state.database.catalog s source = [source.scanRows] → others = []) ∧
      ∀ ex ∈ others, ex.output.isError = false ∧
        ∃ rows, rows.Perm source.rows ∧ ex.next.state.database = c.state.database.setRows t rows := by
  intro cells query stmt resolved
  let value : Int := 0
  have columns (p : Resolved.Expr → Bool) (noRead : ∀ i, p (.column i) = false) :
      stmt.clockExpressions.any p = false := by
    simp [stmt, cells, query, Resolved.Statement.clockExpressions_copy, Resolved.Query.copyOf_expressions,
      List.any_eq_false, noRead]
  have timed : statementClock clock index stmt = some value := by
    rw [statementClock, Resolved.Statement.readsClock, columns _ (fun i => by
      rw [Resolved.Expr.readsClock_eq, Resolved.Expr.any_step]
      exact Resolved.Expr.readsClockHere_step (.column i))]
    rfl
  have reads : stmt.counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    intro expression member kind
    simp [stmt, cells, query, Resolved.Statement.clockExpressions_copy,
      Resolved.Query.copyOf_expressions] at member
    obtain ⟨i, _, rfl⟩ := member
    rw [Resolved.Expr.any_step]
    exact Resolved.Expr.readsCounterHere_step kind (.column i)
  have known : c.state.counters.firstUnknown stmt.counterReads = none := by simp [reads]
  obtain ⟨runReady, effect, unique, also⟩ := runStatement_copyOf value (c.state.counters.view stmt.counterReads)
    parameters c.state.database s t source target names src dst compatible alias empty
    (valid.1.admitted.table src) ((Database.EveryTable_iff _ _).mp ((Database.NotNull_iff _).mp valid.1.notNull) s source src) typed
  change resolveStatement context c.resolveState statement = .ok (.insertSelect t cells query [] [] none [] none, after) at resolved
  rw [runScriptStep_plainInsertSelect_eq resolved]
  dsimp only [stmt, cells, query] at timed known ⊢
  simp only [timed, known, dst]
  let eval := Resolved.statementContext value (c.state.counters.view stmt.counterReads) parameters c.state.database []
  let produce := insertSelectOutcome value eval c.state.database t target cells [] none none ([] : List Resolved.Query).isEmpty
  change (insertSelectRun _ _ _ _ _ _ _ _ _ _ _ _).ready = true at runReady
  simp only [stmt, cells, query, runStatement, insertSelectRun, dst] at runReady effect unique also
  cases prods : query.productions eval c.state.database (!Resolved.Statement.collectsSource t query [] [] none) with
  | none => dsimp only [eval, stmt, cells, query] at prods; simp only [prods] at runReady; contradiction
  | some list =>
    cases list with
    | nil => simp only [eval, stmt, cells, query] at prods; simp only [prods] at runReady; contradiction
    | cons first others =>
      dsimp only [eval, stmt, cells, query] at prods
      simp only [prods, Option.isNone_none, Bool.true_or, Bool.and_true, ite_true, List.map_map, Function.comp_def]
        at runReady effect unique also ⊢
      rw [ite_eq_left (by exact runReady), effect]
      refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_⟩
      · intro one
        have noOther := List.map_eq_nil_iff.mp (unique one)
        simp [noOther]
      · intro ex mem
        obtain ⟨p, member, rfl⟩ := List.mem_map.mp mem
        obtain ⟨rows, perm, copied⟩ := also _ (List.mem_map_of_mem member)
        change (produce p).effect = .ok _ at copied
        dsimp only [produce, eval, stmt, cells, query] at copied
        rw [copied]
        simp only [StatementExecution.ofWriteEffect]
        exact ⟨rfl, rows, perm, rfl⟩

end Belay.Sqlite.Model
