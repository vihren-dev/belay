module

public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Writes.CopyInsertLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.StructureLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectOutputShapeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectExecutionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

import all Belay.Sqlite.Model.Mutation.Writes.RecordTransfer

public section

set_option doc.verso true

/-! The result of a full-column INSERT from SELECT into an empty compatible table
with a shared rowid alias and no resolved write rules. -/

namespace Belay.Sqlite.Model

/-- For any clock, counters, parameters, names, database and two tables at the given positions,
copy every column with {name}`Resolved.Query.copyOf` and an INSERT without write rules,
conflict clauses, subqueries or RETURNING. Suppose the source satisfies {name}`Table.Admitted`
and {name}`Table.NotNull`, the target is empty, the shapes and target keys pass
{name}`CatalogTable.copyCompatible`, the source has a rowid alias, and every source row
satisfies {name}`LiteralData.typesFit` for the target. Every source cell with a
corresponding target column must be {name}`Value.Normalized` at its target affinity.
Then:
* the run is ready;
* it succeeds with exactly the source rows, in {name}`Table.scanRows` order, at the target;
* a single access order gives no alternatives;
* every alternative succeeds with a permutation of the source rows at the target.
Each effect uses {name}`Database.setRows`, so it retains every other table and the catalog.
Proof sketch: the first scan is the table scan and every other access order permutes it.
{name}`Resolved.Query.productions_copyOf` projects its cells. For each production,
{name}`InsertFits.copy_compatible` gives the copied rows and {name}`insertSelectOutcome_fits`
gives the effect. A shared rowid alias rules out a separate transfer of implicit rowids. -/
theorem runStatement_copyOf (clock : Int) (counters : Counters) (parameters : List Value) (database : Database)
    (s t : Nat) (source target : Table) (names : List String) {aliasPos : Nat}
    (src : database.table s = some source) (dst : database.table t = some target)
    (compatible : source.shape.copyCompatible target.shape (database.keys t target) = true)
    (alias : source.shape.rowidAlias = some aliasPos) (empty : target.rows = [])
    (admitted : source.Admitted) (notNull : source.NotNull)
    (typed : ∀ row ∈ source.rows, LiteralData.typesFit target.shape row = true)
    (normalized : ∀ row ∈ source.rows, ∀ (i : Nat) (c : CatalogColumn) (v : Value),
      target.shape.columns[i]? = some c → row.values[i]? = some v → Value.Normalized c.affinity v) :
    let cells := (List.range target.shape.columns.length).map Resolved.SourceCell.source
    let query := Resolved.Query.copyOf s source.shape.columns.length names
    let run := runStatement clock counters parameters (.insertSelect t cells query [] [] none [] none) database
    run.ready = true ∧ run.effect = .ok (database.setRows t source.scanRows) ∧
      (Table.accessOrders database.catalog s source = [source.scanRows] → run.alternatives = []) ∧
      ∀ alt ∈ run.alternatives, ∃ rows, rows.Perm source.rows ∧ alt.effect = .ok (database.setRows t rows) := by
  let ctx := Resolved.statementContext clock counters parameters database []
  let cells := (List.range target.shape.columns.length).map Resolved.SourceCell.source
  let query := Resolved.Query.copyOf s source.shape.columns.length names
  let prod := fun order : List Row => ({ rows := order.map Row.values, failure := none } : SourceProduction)
  let outcome := insertSelectOutcome clock ctx database t target cells [] none none true
  have effect (rows : List Row) (perm : rows.Perm source.rows) :
      (outcome (prod rows)).effect = .ok (database.setRows t rows) ∧ (outcome (prod rows)).ready = true := by
    obtain ⟨fits, copied⟩ := InsertFits.copy_compatible ctx compatible alias empty admitted notNull perm typed normalized
    obtain ⟨eff, ready, _⟩ := insertSelectOutcome_fits clock ctx database t target cells [] none true _ fits rfl
    exact ⟨eff.trans (congrArg (fun rs => (Except.ok (database.setRows t rs) : Effect)) copied), ready⟩
  obtain ⟨tail, orders⟩ := List.head?_eq_some_iff.mp (Table.accessOrders_head database.catalog s source)
  let others := ((tail.map prod).filter (fun p => !(p == prod source.scanRows))).eraseDups
  have prods : query.productions ctx database (!Resolved.Statement.collectsSource t query [] [] none) =
      some (prod source.scanRows :: others) := by
    have quiet : ctx.Quiet := by
      simp [Resolved.EvalContext.quiet_iff, ctx, Resolved.statementContext_nil, Resolved.EvalContext.plain_subqueries]
    have certain : ctx.Certain := by
      simp [Resolved.EvalContext.certain_iff, ctx, Resolved.statementContext_nil, Resolved.EvalContext.plain_subqueries]
    rw [Resolved.Query.productions_copyOf _ _ _ _ _ _ quiet certain src admitted, orders]
    change some ((prod source.scanRows :: tail.map prod).eraseDups) = _
    rw [List.eraseDups_cons]
  have other (p : SourceProduction) (m : p ∈ others) :
      ∃ rows, rows.Perm source.rows ∧ (outcome p).effect = .ok (database.setRows t rows) ∧ (outcome p).ready = true := by
    obtain ⟨rows, member, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_eraseDups.mp m)).1
    have perm := Table.accessOrders_perm database.catalog s source ((Table.rowidsDistinct_iff_nodup _).mp admitted.rowidsDistinct) rows
      (orders ▸ List.mem_cons_of_mem _ member)
    exact ⟨rows, perm, effect rows perm⟩
  have main := effect source.scanRows source.scanRows_perm
  have ready : (others.map outcome).all (fun item => item.ready && item.effect.isModeled) = true := by
    apply List.all_eq_true.mpr
    intro item member
    obtain ⟨p, m, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, _, eff, ok⟩ := other p m
    simp [eff, ok, Effect.isModeled]
  change (insertSelectRun clock counters parameters t cells query [] [] none [] none database).ready = true ∧ _
  change _ ∧ (insertSelectRun clock counters parameters t cells query [] [] none [] none database).effect = _ ∧
    (_ → (insertSelectRun clock counters parameters t cells query [] [] none [] none database).alternatives = []) ∧
    ∀ alt ∈ (insertSelectRun clock counters parameters t cells query [] [] none [] none database).alternatives, _
  unfold insertSelectRun
  dsimp only [ctx] at prods
  simp only [dst, cells, recordTransfer_source, RecordTransfer.cells_source, RecordTransfer.productions, prods]
  refine ⟨?_, main.1, ?_, ?_⟩
  · change (((outcome (prod source.scanRows)).ready && (others.map outcome).all _ && _) && _ && _ && _ && _) = true
    rw [main.2, ready, RecordTransfer.rowids, Resolved.subqueriesPlain_nil]
    have projected : (Resolved.fixedCells cells) = [] := by
      simp [Resolved.fixedCells, cells, List.filterMap_map, Function.comp_def]
    have fixed : Resolved.cellsReady ctx [Resolved.fixedCells cells] = true := by
      rw [projected, Resolved.cellsReady_empty]
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨rfl, fixed⟩, by simp [LiteralData.upsertIndexReady, Resolved.upsertJsonReady_empty]⟩
  · intro one
    rw [orders] at one
    obtain rfl := (List.cons.inj one).2
    rfl
  · intro alt m
    change alt ∈ (others.map outcome).map _ at m
    obtain ⟨item, im, rfl⟩ := List.mem_map.mp m
    obtain ⟨p, pm, rfl⟩ := List.mem_map.mp im
    obtain ⟨rows, perm, eff, _⟩ := other p pm
    exact ⟨rows, perm, eff⟩

/-! A script step that copies rows from one table to another, including the
connections and outputs for alternative scans. -/

/-- Consider any script step on a connection with valid current and saved databases for the
resolution profile. Its source and empty target must be present at the given positions.
The source must have a rowid alias, its definition and the target keys must pass
{name}`CatalogTable.copyCompatible` for the target definition, and every source row must
satisfy {name}`LiteralData.typesFit` for that definition. Each corresponding source
cell must be {name}`Value.Normalized` at its target affinity. If the statement resolves to a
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
    (typed : ∀ row ∈ source.rows, LiteralData.typesFit target.shape row = true)
    (normalized : ∀ row ∈ source.rows, ∀ (i : Nat) (c : CatalogColumn) (v : Value),
      target.shape.columns[i]? = some c → row.values[i]? = some v → Value.Normalized c.affinity v) :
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
    (valid.1.admitted.table src) ((Database.EveryTable_iff _ _).mp ((Database.NotNull_iff _).mp valid.1.notNull) s source src) typed normalized
  change resolveStatement context c.resolveState statement = .ok (.insertSelect t cells query [] [] none [] none, after) at resolved
  rw [runScriptStep_plainInsertSelect_eq resolved]
  dsimp only [stmt, cells, query] at timed known ⊢
  simp only [timed, known, dst, recordTransfer_source, RecordTransfer.cells_source, RecordTransfer.productions]
  let eval := Resolved.statementContext value (c.state.counters.view stmt.counterReads) parameters c.state.database []
  let produce := insertSelectOutcome value eval c.state.database t target cells [] none none ([] : List Resolved.Query).isEmpty
  change (insertSelectRun _ _ _ _ _ _ _ _ _ _ _ _).ready = true at runReady
  simp only [stmt, cells, query, runStatement, insertSelectRun, dst, recordTransfer_source, RecordTransfer.cells_source, RecordTransfer.productions] at runReady effect unique also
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
