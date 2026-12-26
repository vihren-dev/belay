module

public import Belay.Sqlite.Model.Execution.Dispatch.Materialize
public import Belay.Sqlite.Model.Execution.Dispatch.RowLayout
public import Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! A successful unordered copy can have a single reply and many distinct
successors. Keep a witness plus the row assignment shared by its images. -/

namespace Belay.Sqlite.Model

/-- All locations of one group currently contain its witness. They change
together when a point observation restricts the group. -/
structure RowGroup where
  /-- Occurrences remaining after the observations so far. -/
  assignment : RowAssignment
  /-- Live, saved and durable copies sharing the same choices. -/
  locations : List RowLocation

/-- The images receiving a new table under {name}`SqliteSystem.publishSession`.
A file-backed MAIN write outside a transaction refreshes unlocked peers,
including their rollback snapshots. A TEMP write is private. -/
def SqliteSystem.copyLocations (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (slot : SchemaId) (name : Identifier) : List RowLocation := Id.run do
  let own : RowLocation := ⟨.live id slot, name⟩
  let some file := h.file | return [own]
  if slot != .main || h.session.state.snapshot.isSome then return [own]
  let peers := s.handles.flatMap fun (other, peer) =>
    if other == id || peer.file != some file || peer.access != .unlocked then []
    else
      let visible : RowLocation := ⟨.live other .main, name⟩
      if peer.session.state.snapshot.isSome then [visible, ⟨.saved other .main, name⟩]
      else [visible]
  return own :: ⟨.file file, name⟩ :: peers

/-- Recognize a single free group. The query must produce a fixed bag,
without slicing, ordering or a fault. A compound or aggregate requires a
separate order argument. Use the same production and conversion as
{name}`materializeRun`, without asking for the list of permutations. -/
def Resolved.Query.freeCopy (query : Resolved.Query) (context : Resolved.EvalContext)
    (frame : Database) : Option SourceProduction := do
  guard (!query.aggregate && query.compound.isNone && query.orderBy.isEmpty &&
    query.limit.isNone && query.offset == 0 && query.limitParameter.isNone &&
    query.offsetParameter.isNone && query.distinct.isNone)
  let source ← query.source context frame
  guard (query.listableOn context source.rows && (query.settledRun context source.rows).fault == .none)
  let sample ← query.productionOver context source true
  guard sample.failure.isNone
  return sample

/-- Try one unordered copy after the normal preparation and dependency
checks. A refusal delegates to the ordinary session evaluator, including
busy replies and statement errors. No refusal is a SQL result. -/
def SqliteSystem.delayCopy (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (p : PreparedSql) (profile : Profile) (clock : Option Clock) (index : Nat)
    (params : List Value) : Option (SystemExecution × RowGroup) := do
  let plan := p.livePlan h
  guard (plan.statement matches .createTableAs ..)
  let connection := h.session
  let idle := connection.state.snapshot.isNone
  guard (journal (s.locks id h) h.access p.wanted.main idle plan.statement matches .proceed)
  let target ← connection.focus plan.slot
  let stmt ← (plan.program connection.state.database).toOption
  let .createTableAs pos name shape flex query subqueries := stmt | none
  let value ← statementClock clock index stmt
  guard (target.state.counters.firstUnknown stmt.counterReads).isNone
  let frame ← (scanFrame plan.inputs connection.state.database target.state.database).toOption
  let counters := target.state.counters.view stmt.counterReads
  let context := Resolved.statementContext value counters params frame subqueries
  let sample ← query.freeCopy context frame
  let effect := materializeEffect target.state.database pos name shape flex sample
  guard (effect matches .ok _)
  let x ← (plan.finish profile connection target stmt value index params frame { effect, ready := true }).toOption
  guard (x.transition matches .next _)
  let next := s.publishSession id h plan p.wanted x
  let locations := s.copyLocations id h plan.slot name
  let group := Bags.Assignment.fresh 1 (sample.rows.map (materializedValues shape.columns flex))
  return (⟨x.output, next⟩, ⟨group, locations⟩)

/-- Recover the program for a direct or prepared request. Reuse an
unexpired plan and install the replacement after a modern reprepare.
A failed prepare or expired legacy handle falls back to the ordinary
execution path for its exact reply and preparation effects. -/
def SqliteSystem.activeProgram (s : SqliteSystem) (id : Int) (key : Option Int)
    (context : ResolveContext) (sql : Syntax.Statement) : Option (SqliteHandle × PreparedSql) := do
  let h ← s.handles.lookup id
  match key with
  | none =>
    let .ready next p ← (h.compile (s.locks id h) context .v2 sql).toOption | none
    return (next, p)
  | some k =>
    let p ← h.statements.lookup k
    if p.current h then return (h, p)
    guard (!(p.api matches .v1))
    let .ready next fresh ← (h.compile (s.locks id h) context p.api p.sql).toOption | none
    return (next.save k fresh, fresh)

end Belay.Sqlite.Model
