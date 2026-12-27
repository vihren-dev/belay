module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteFinishLaws
public import Belay.Sqlite.Model.Execution.Dispatch.Coverage
import Belay.Sqlite.Model.Mutation
import Belay.Sqlite.Model.Query
import all Belay.Sqlite.Model.Execution.Dispatch.Coverage
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Transfer partial orders while keeping the explicit coverage gap. -/

namespace Belay.Sqlite.Model.LayoutAssignment

variable (f : Lookup) (id : Int)

/-- For every rule-free INSERT SELECT order with no commit or private edit, matched transaction
flags, unchanged target lookup and agreeing scan catalogs and dependencies,
installing rows preserves the error or maps the finished order by {name}`onWrite`.
Proof sketch: absence gives the same gap. For a production, transfer
the context, transfer decision and outcome, preserving the readiness
test. Without rules the alternative has no companion images, so apply
{name}`finish_insertSelect` when the test succeeds. -/
private theorem order_install (p : SchemaPlan) (profile : Profile) (c : SchemaConnection) (t : Connection)
    (ordinary : p.statement.commits = false) (edit : p.privateEdit = none)
    (snap : t.state.snapshot.isSome = c.state.snapshot.isSome)
    (index : Nat) (clock : Int) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query)
    (miss : ∀ obj, t.state.database.catalog[target]? = some obj → f (.live id p.slot) obj.name = none)
    (a b : Database) (source : b.catalog = a.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees b a none none)
    (table : Table) (prod : Option SourceProduction) :
    let order := fun (d : SchemaConnection) (u : Connection) (frame : Database) =>
      insertOrderAttempt frame (fun stmt alt => p.finish profile d u stmt clock index params frame alt.toRun)
        params u clock target cells q clauses returning algorithm subs table prod
    order (onConnection f id c) (onFocus f id p.slot t) b =
      (order c t a).map (onWrite f id p.slot c.state.snapshot.isSome) := by
  cases prod with
  | none => rfl
  | some prod =>
    obtain ⟨own, nested⟩ := (q.dependencies_iff ..).mp reads
    let live := database f (.live id p.slot)
    have cat : (live t.state.database).catalog = t.state.database.catalog := rfl
    simp only [insertOrderAttempt, show (onFocus f id p.slot t).state.counters = t.state.counters from rfl,
      show (onFocus f id p.slot t).state.database = live t.state.database from rfl,
      Resolved.statementContext_agrees clock _ params b a subs none none nested,
      recordTransfer_agrees target cells q algorithm none table cat source own, cat,
      insertSelectOutcome_mapTarget live t.state.database target cat (database_setRows miss)
        clock _ table _ clauses algorithm _ prod none none]
    have ready (r : StatementRun) : (r.mapTarget live).ready = r.ready := rfl
    simp only [ready]
    split
    · let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
      let ctx := Resolved.statementContext clock (t.state.counters.view stmt.counterReads) params a subs
      let plan := recordTransfer target cells q algorithm none t.state.database a table
      let r := insertSelectOutcome clock ctx t.state.database target table (plan.cells cells)
        clauses algorithm none subs.isEmpty prod
      let alt : StatementRun.Alternative :=
        { effect := r.effect, counts := r.counts, keyRows := r.keyRows, images := r.images }
      exact finish_insertSelect f id p profile c t ordinary edit snap index clock params target cells q
        clauses returning algorithm subs a b nested alt.toRun rfl
    · rfl

/-- For any handle and rule-free INSERT SELECT, assume no commit or
private edit, matching snapshot flags, a lookup missing the destination
and scan frames agreeing on the catalog and dependencies. Transforming
the inputs of {name}`incompleteAttemptsWith` maps every result by
{name}`onWrite`, retaining missing orders as errors. A missing table
or absent attempt list still gives no witnesses.
Proof sketch: {name}`Resolved.Query.productionAttempts_agrees` gives
the same orders, then apply {name}`order_install` to each. -/
theorem incomplete_insertSelect (p : SchemaPlan) (profile : Profile) (c : SchemaConnection) (t : Connection)
    (ordinary : p.statement.commits = false) (edit : p.privateEdit = none)
    (snap : t.state.snapshot.isSome = c.state.snapshot.isSome)
    (index : Nat) (clock : Int) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query)
    (miss : ∀ obj, t.state.database.catalog[target]? = some obj → f (.live id p.slot) obj.name = none)
    (a b : Database) (source : b.catalog = a.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees b a none none) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
    let partials := fun (d : SchemaConnection) (u : Connection) (frame : Database) =>
      incompleteAttemptsWith frame (fun s alt => p.finish profile d u s clock index params frame alt.toRun)
        params u stmt clock
    partials (onConnection f id c) (onFocus f id p.slot t) b =
      (partials c t a).map (Except.map (onWrite f id p.slot c.state.snapshot.isSome)) := by
  obtain ⟨own, nested⟩ := (q.dependencies_iff ..).mp reads
  have same : (onFocus f id p.slot t).state.database.table target = t.state.database.table target :=
    database_table_at miss
  simp only [incompleteAttemptsWith, same, show (onFocus f id p.slot t).state.counters = t.state.counters from rfl,
    Resolved.statementContext_agrees clock _ params b a subs none none nested, q.productionAttempts_agrees _ _ source own]
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro prod _
    exact order_install f id p profile c t ordinary edit snap index clock params target cells q clauses
      returning algorithm subs miss a b source reads _ prod
  · rfl

/-- For any local plan with successful focus, clock and counters and
a valid scan, attempts choose the full run list when ready and retain
the leading gap ahead of the partial list otherwise. Proof sketch:
substitute each successful check and split on readiness. -/
private theorem attempts_eq (p : SchemaPlan) (c : SchemaConnection) (t : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (frame : Database) (value : Int)
    (focus : c.focus p.slot = some t) (localOnly : p.checkAll = false)
    (time : statementClock clock index p.statement = some value)
    (counts : t.state.counters.firstUnknown p.statement.counterReads = none)
    (scan : scanFrame p.inputs c.state.database t.state.database = .ok frame) :
    let run := t.state.statementRun value params p.statement none frame (some c.state.database)
    p.attempts c profile clock index params =
      .ok (if !run.ready then .error unmodeledHere :: incompleteAttemptsWith frame
          (fun stmt alt => p.finish profile c t stmt value index params frame alt.toRun)
          params t p.statement value
        else (run :: run.alternatives.map StatementRun.Alternative.toRun).map
          (p.finish profile c t p.statement value index params frame)) := by
  simp [SchemaPlan.attempts, focus, SchemaPlan.program, localOnly, time, counts, scan,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  split <;> rfl

/-- For every successful focus, the target and session agree on snapshot
presence. Proof sketch: focus fails if a required slot is absent.
Otherwise the saved database is projected exactly when present. -/
private theorem focus_snapshot (c : SchemaConnection) (slot : SchemaId) (t : Connection)
    (focus : c.focus slot = some t) : t.state.snapshot.isSome = c.state.snapshot.isSome := by
  cases h : c.state.database.get slot <;> cases s : c.state.snapshot <;>
    simp [SchemaConnection.focus, h, s] at focus
  · subst t; rfl
  · rename_i _ old
    cases z : old.get slot <;> simp [z] at focus
    subst t; rfl

/-- For every handle and local rule-free INSERT SELECT without a private
edit, assume successful focus, clock, counters and scans, a lookup
missing the destination and agreeing scan catalogs and dependencies.
Then readiness agrees, attempts retain every error and map each complete
execution by {name}`onWrite`, and the original list begins with a gap
whenever unready. Mapping preserves that gap even with no witnesses.
No conclusion applies when the common inputs are unavailable.

Proof sketch: {name}`focus_install` gives the second focus and
{name}`SqlState.statementRun_insertSelect_install` transports readiness.
Apply {name}`SchemaPlan.ready_insertSelect_install` when ready, and otherwise preserve
the leading error and apply {name}`incomplete_insertSelect` to the tail. -/
theorem attempts_insertSelect_install (p : SchemaPlan) (c : SchemaConnection) (t : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    {pos cells q clauses returning algorithm subs first second value}
    (focus : c.focus p.slot = some t) (localOnly : p.checkAll = false) (edit : p.privateEdit = none)
    (shape : p.statement = .insertSelect pos cells q clauses returning algorithm subs none)
    (miss : ∀ obj, t.state.database.catalog[pos]? = some obj → f (.live id p.slot) obj.name = none)
    (time : statementClock clock index p.statement = some value)
    (counts : t.state.counters.firstUnknown p.statement.counterReads = none)
    (scan : scanFrame p.inputs c.state.database t.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot t).state.database = .ok second)
    (source : second.catalog = first.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees second first none none) :
    let ready := fun (d : SchemaConnection) (u : Connection) (frame : Database) =>
      (u.state.statementRun value params p.statement none frame (some d.state.database)).ready
    ready (onConnection f id c) (onFocus f id p.slot t) second = ready c t first ∧
    ∃ orders, p.attempts c profile clock index params = .ok orders ∧
      p.attempts (onConnection f id c) profile clock index params =
        .ok (orders.map (Except.map (onWrite f id p.slot c.state.snapshot.isSome))) ∧
      (ready c t first = false → orders.head? = some (.error unmodeledHere)) := by
  have focused : (onConnection f id c).focus p.slot = some (onFocus f id p.slot t) := by
    rw [focus_install, focus]; rfl
  have ordinary : p.statement.commits = false := by rw [shape]; rfl
  have snap := focus_snapshot c p.slot t focus
  have same := SqlState.statementRun_insertSelect_install f (.live id p.slot) t.state
    (onFocus f id p.slot t).state pos miss rfl rfl value params cells q clauses returning algorithm
    subs first second source reads (some c.state.database) (some (onConnection f id c).state.database)
  have flags := congrArg StatementRun.ready same
  dsimp only [StatementRun.mapTarget] at flags
  dsimp only
  cases ready : (t.state.statementRun value params p.statement none first
      (some c.state.database)).ready with
  | true =>
    have result := SchemaPlan.ready_insertSelect_install p f id c t profile clock index params
      focus localOnly shape miss time counts scan other source reads ready ordinary edit snap
    obtain ⟨original, _⟩ := SchemaPlan.attempts_insertSelect p f id c t profile clock index params
      focus localOnly shape miss time counts scan other source reads ready
    rw [original] at result
    exact ⟨by rw [shape, flags, ← shape, ready], _, original, result, by simp⟩
  | false =>
    rw [shape] at ready
    rw [attempts_eq p _ _ profile clock index params first value focus localOnly time counts scan,
      attempts_eq p _ _ profile clock index params second value focused localOnly time counts other,
      shape, flags, ready]
    refine ⟨rfl, _, rfl, ?_, fun _ => rfl⟩
    simp only [Bool.not_false, ↓reduceIte, List.map_cons]
    have eq := incomplete_insertSelect f id p profile c t ordinary edit snap index value params pos cells q
      clauses returning algorithm subs miss first second source reads
    dsimp only at eq
    rw [eq]
    rfl

end Belay.Sqlite.Model.LayoutAssignment
