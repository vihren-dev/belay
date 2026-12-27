module

public import Belay.Sqlite.Model.Execution.Dispatch.GroupedInsertLaws

public import Belay.Sqlite.Model.Execution.Dispatch.WriteIncompleteLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PublishLayoutLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadSessionLaws
public import Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ClockRetentionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Transfer an admitted INSERT SELECT through recorded execution and
publication to the acting handle, backing file and peers. -/

namespace Belay.Sqlite.Model.SqliteSystem
open LayoutAssignment

/-- For every idle, admitted statement with a known clock and
an available attempt list, recorded execution reports exactly the
successful entries with their published successors in order. An empty
or wholly failed list reports no witnesses.

Proof sketch: a known clock bypasses fallback. If sequencing fails,
execution filters the attempts directly. Otherwise sequencing recovers
every successful entry and the first becomes the primary result. -/
private theorem published_orders (s : SqliteSystem) (id : Int) (h : SqliteHandle) (p : PreparedSql)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    {value orders}
    (idle : h.session.state.snapshot = none)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (listed : (p.livePlan h).attempts h.session profile clock index params = .ok orders) :
    SystemStep.reported (s.executePlan id h p profile clock index params true) =
      orders.filterMap fun attempt => attempt.toOption.map fun x =>
        SystemExecution.mk x.output (s.publishSession id h (p.livePlan h) p.wanted x) := by
  have supplied : (p.livePlan h).recordedClock h clock = clock := by
    cases reads : (p.livePlan h).statement.readsClock <;> cases clock <;>
      simp [statementClock, SchemaPlan.recordedClock, reads] at time ⊢
  have off : h.session.state.snapshot.isNone = true := by simp [idle]
  rw [off] at access
  simp only [executePlan, off, access, supplied, listed, Id.run, Except.bind, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases complete : orders.mapM _root_.id with
  | error => rfl
  | ok xs =>
    rw [sequenced complete]
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [SystemStep.reported, SystemStep.executions, List.map_cons, List.filterMap_cons,
        Except.toOption, Option.map_some, List.filterMap_map, Function.comp_def, List.filterMap_eq_map']
      rfl

/-- For any idle session, plan and attempted executions, assume that on
its backing file the actor's and refreshed peers' transformations all
give the same database as the file transformation for every database.
No such agreement is needed for memory-only sessions. Publishing the
transformed attempts reports exactly the original successful pairs with
installation applied to each successor.

Proof sketch: induct over attempts, skipping errors. With no prior
snapshot, {name}`onWrite` uses the live transformation. It preserves
transition success, so {name}`install_publishSession` handles each pair. -/
private theorem install_published_orders (f : Lookup) (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (orders : List (Except String SchemaExecution))
    (idle : h.session.state.snapshot = none)
    (agree : ∀ file, h.file = some file → ∀ db,
      database f (.live id .main) db = database f (.file file) db ∧ Mirrors f s id file db) :
    let published := fun (sys : SqliteSystem) (k : SqliteHandle) (xs : List (Except String SchemaExecution)) =>
      xs.filterMap fun attempt => attempt.toOption.map fun x =>
        SystemExecution.mk x.output (sys.publishSession id k plan wanted x)
    published (install f s) (onHandle f id h)
        (orders.map (Except.map (onWrite f id plan.slot h.session.state.snapshot.isSome))) =
      (published s h orders).map fun x => SystemExecution.mk x.output (install f x.next) := by
  dsimp only
  rw [idle]
  induction orders with
  | nil => rfl
  | cons attempt tail ih =>
    cases attempt with
    | error => exact ih
    | ok x =>
      let y := onWrite f id plan.slot false x
      have success : (x.transition matches .next _) = (y.transition matches .next _) := by
        simp only [y, onWrite]
        cases x.transition with
        | next => rfl
        | halt o => cases o <;> rfl
      have result := install_publishSession f s id h plan wanted x y success rfl
        (fun file backing => agree file backing _)
      exact congr (congrArg List.cons (congrArg (SystemExecution.mk x.output) result.symm)) ih

/-- For every active recorded statement with known
clock, journal admission and no prior snapshot, assume installation
maps the successful attempt list by {name}`onWrite`, preserving all
errors. Require agreement across the acting MAIN, its file and mirrored
peers whenever the handle has a file. Then the recorded call after
installation reports precisely the original outputs in order with
installation applied to each successor. This includes witnesses beside
a coverage gap. No claim follows for failed premises.
Proof sketch: preparation preserves the selected plan, and locks and
transaction flags preserve journal admission. Use {name}`published_orders`
on both executions, then commute publication with installation. -/
theorem recordedCall_orders_install (f : Lookup)
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {value orders}
    (idle : h.session.state.snapshot = none)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (before : (p.livePlan h).attempts h.session ctx.profile clock index params = .ok orders)
    (after : (p.livePlan h).attempts (onConnection f id h.session) ctx.profile clock index params =
      .ok (orders.map (Except.map (onWrite f id (p.livePlan h).slot h.session.state.snapshot.isSome))))
    (agree : ∀ file, h.file = some file → ∀ db,
      database f (.live id .main) db = database f (.file file) db ∧ Mirrors f s id file db) :
    SystemStep.reported ((install f s).recordedCall id key ctx clock index sql params) =
      (SystemStep.reported (s.recordedCall id key ctx clock index sql params)).map
        fun x => SystemExecution.mk x.output (install f x.next) := by
  have act := active_installed f id ctx sql active
  have plan := livePlan_onHandle f id h p (catalogs_schemas ..)
  have access' : journal ((install f s).locks id (onHandle f id h)) (onHandle f id h).access
      p.wanted.main (onHandle f id h).session.state.snapshot.isNone
      (p.livePlan (onHandle f id h)).statement = .proceed := by
    rw [locks_install, plan]
    simpa only [onHandle, onConnection, Option.isNone_map, SqliteHandle.access] using access
  rw [recordedCall_active active, recordedCall_active act,
      published_orders s id h p _ _ _ _ idle time access before,
      published_orders (install f s) id (onHandle f id h) p _ _ _ _
        (by simp [onHandle, onConnection, idle]) (plan ▸ time) access' (by rw [plan]; exact after), plan]
  exact install_published_orders f s id h _ _ orders idle agree

/-- For every active recorded direct or prepared rule-free INSERT SELECT
from an idle session, require journal admission, local execution without
a private edit, successful focus, known time and counters and successful
scans. Assume installation misses the destination and the scans agree
on catalogs and satisfy {name}`Resolved.Query.InsertReads`. For any backing file, the actor's MAIN
and the peer images in {name}`Mirrors` must transform every database
as the file does. Then {name}`SystemStep.reported` after installation
lists the same outputs in order with each corresponding installed
successor, including witnesses retained beside a gap. This equality
concerns reported executions only. If a premise fails it gives no claim.

Proof sketch: transport attempt lists using {name}`attempts_insertSelect_install`
and apply {name}`recordedCall_orders_install` to the two executions. -/
theorem recordedCall_insertSelect_install (f : Lookup)
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {t pos cells q clauses returning algorithm subs first second value}
    (idle : h.session.state.snapshot = none)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some t)
    (localOnly : (p.livePlan h).checkAll = false) (edit : (p.livePlan h).privateEdit = none)
    (shape : (p.livePlan h).statement = .insertSelect pos cells q clauses returning algorithm subs none)
    (miss : ∀ obj, t.state.database.catalog[pos]? = some obj → f (.live id (p.livePlan h).slot) obj.name = none)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (counts : t.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database t.state.database = .ok first)
    (other : scanFrame (p.livePlan h).inputs (onConnection f id h.session).state.database
      (onFocus f id (p.livePlan h).slot t).state.database = .ok second)
    (source : second.catalog = first.catalog)
    (reads : q.InsertReads subs params second first)
    (agree : ∀ file, h.file = some file → ∀ db,
      database f (.live id .main) db = database f (.file file) db ∧ Mirrors f s id file db) :
    SystemStep.reported ((install f s).recordedCall id key ctx clock index sql params) =
      (SystemStep.reported (s.recordedCall id key ctx clock index sql params)).map
        fun x => SystemExecution.mk x.output (install f x.next) := by
  obtain ⟨_, _, before, after, _⟩ := attempts_insertSelect_install f id (p.livePlan h)
    h.session t ctx.profile clock index params focus localOnly edit shape miss time counts scan
    other source reads
  exact recordedCall_orders_install f active clock index params idle access
    time before after agree

/-- For every complete original call and second result whose reported
list transports each original successor under installation, an execution
belongs to the second list exactly when its output and successor arise
together from one original execution. This includes an empty tail and
duplicate entries. No original gap is covered. Proof sketch: unfold
the complete list and decompose membership in the mapped list. -/
theorem reported_install_iff (f : Lookup) {x : SystemExecution} {rest : List SystemExecution}
    {before after : SystemStep × List SystemExecution}
    (call : before = (.continued x.output x.next rest, []))
    (mapped : SystemStep.reported after = (SystemStep.reported before).map
      fun z => SystemExecution.mk z.output (install f z.next)) (y : SystemExecution) :
    y ∈ SystemStep.reported after ↔
      ∃ z ∈ x :: rest, z.output = y.output ∧ install f z.next = y.next := by
  rw [mapped, call, List.mem_map]
  cases y
  simp only [SystemStep.reported, SystemStep.executions, SystemExecution.mk.injEq]

end Belay.Sqlite.Model.SqliteSystem

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- For every active rule-free INSERT SELECT satisfying the grouped
dispatch checks of {name}`RowCandidate.search_grouped_insert`, assume
valid products and stable storage, journal admission, local focus,
known inputs and no private edit. Every old assignment must miss the
target, preserve the scan catalog and dependencies and agree across
the live MAIN image, backing file and peers. For every budget, output
and successor, {name}`RowCandidate.search` satisfies {name}`RowSearch.Represents`
exactly when a represented input has that ordinary reported pair.
No claim follows for failed premises.
Proof sketch: transport calls using {name}`SqliteSystem.recordedCall_insertSelect_install`
and apply {name}`RowCandidate.search_grouped_insert_exact`. -/
theorem RowCandidate.search_insert_sql (c : RowCandidate)
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {pos cells q locs target n next rest keep added}
    (active : c.system.activeProgram id key ctx sql = some (h, p))
    (insert : (p.livePlan h).statement = .insertSelect pos cells q [] [] none [] none)
    {original : SqliteHandle} (single : c.system.handles = [(id, original)])
    (idle : h.statements.isEmpty = true ∧ h.session.state.snapshot.isNone = true ∧
      h.access = .unlocked)
    (main : (p.livePlan h).slot = .main) (localOnly : (p.livePlan h).checkAll = false)
    (held : c.components.mapM SqliteComponent.finiteLocations = some locs)
    (allowed : locs.flatten.all (fun loc => match loc.image with
      | .live who slot => who == id && slot == .main
      | .file path => h.file == some path
      | .saved .. => false) = true)
    (independent : (p.livePlan h).independentInsert id h c.system locs.flatten = some target)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (ran : c.system.recordedCall id key ctx clock index sql params =
      (.continued (.done n) next rest, []))
    (moved : c.components.mapM
      (SqliteComponent.moveFinite c.system next h.session.state.database.main.catalog none) = some keep)
    (grouped : SystemExecution.groupLayouts ⟨.done n, next⟩ rest target = some added)
    (before : WellFormed c.components c.system) (initial : c.system.StableStorage)
    (wf : WellFormed (added ++ c.components) next) (stable : next.StableStorage)
    {t first value}
    (access : SqliteSystem.journal (c.system.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some t)
    (edit : (p.livePlan h).privateEdit = none)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (counts : t.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database t.state.database = .ok first)
    (frame : ∀ a, Realizes c.components a →
      let f := lookup a
      (∀ obj, t.state.database.catalog[pos]? = some obj → f (.live id (p.livePlan h).slot) obj.name = none) ∧
      (∀ file, h.file = some file → ∀ db,
        database f (.live id .main) db = database f (.file file) db ∧ Mirrors f c.system id file db) ∧
      ∃ second, scanFrame (p.livePlan h).inputs (onConnection f id h.session).state.database
        (onFocus f id (p.livePlan h).slot t).state.database = .ok second ∧
        second.catalog = first.catalog ∧ (∀ r ∈ q.dependencies [], r.Agrees second first none none))
    (answer : Output) (targetSystem : SqliteSystem) :
    (c.search id key ctx clock index sql params budget).Represents answer targetSystem ↔
      ∃ u, representation.γ c u ∧ SystemExecution.mk answer targetSystem ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  apply search_grouped_insert_exact c active insert single idle main localOnly held allowed
    independent clock index params budget ran moved grouped before initial wf stable _ answer targetSystem
  intro a real y
  obtain ⟨miss, agree, _, other, source, reads⟩ := frame a real
  have off : h.session.state.snapshot = none := by simpa using idle.2.1
  exact SqliteSystem.reported_install_iff (lookup a) (x := ⟨.done n, next⟩) ran
    (SqliteSystem.recordedCall_insertSelect_install (lookup a) active clock index params off
      access focus localOnly edit insert miss time counts scan other source
      (.of_dependencies source reads) agree) y

end Belay.Sqlite.Model
