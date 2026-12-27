module

public import Belay.Core.Symbolic
public import Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics

public section

set_option doc.verso true

/-! Query footprints justify sharing observations across scan frames. -/

namespace Belay.Sqlite.Model

variable (q : Resolved.Query) (nested : List Resolved.Query) (first second : Database)
  (h : ∀ r ∈ q.dependencies nested, r.Agrees first second none none)

include h in
/-- For every query, nested index and two scan frames that agree on all
{name}`Resolved.Query.dependencies`, changing the scan frame preserves the
entire {name}`SqlState.statementRun` for any fixed state, time, parameters
and companion images. Both {name}`Resolved.QueryRead.Agrees` and the
runs use no initial image. Without agreement there is no assertion.
Proof sketch: rewrite the shared context, query run and nested answer.
The ordinary evaluator then uses the same effects and readiness check. -/
theorem SqlState.query_frame (s : SqlState) (value : Int) (params : List Value)
    (images : Option (Schemas Database)) :
    s.statementRun value params (.query q nested) none first images =
      s.statementRun value params (.query q nested) none second images := by
  obtain ⟨own, others⟩ := (q.dependencies_iff ..).mp h
  simp only [SqlState.statementRun, runStatement, Resolved.Query.described_eq,
    q.runOn_agrees value _ params first second nested none none own others,
    Resolved.statementContext_agrees value _ params first second nested none none others,
    q.nestedAnswer_agrees nested _ own others]

include h in
/-- For any query, nested index, pair of scan frames, state, time,
parameters, run and transition, agreement on {name}`Resolved.Query.dependencies`
implies equal {name}`Output.ofStep` results with each frame replacing the
state database. Both {name}`Resolved.QueryRead.Agrees` and the output
computation use no initial image. A disagreement imposes no
conclusion. Proof sketch: substitute permitted and possible outcomes in the
query arm. A halted step has the same error in both frames. -/
theorem Output.query_frame (s : SqlState) (value : Int) (params : List Value)
    (run : StatementRun) (tr : SqlTransition) :
    Output.ofStep value params (.query q nested) {s with database := first} run tr =
    Output.ofStep value params (.query q nested) {s with database := second} run tr := by
  cases tr <;> simp only [Output.ofStep, possibleOutput,
    q.permittedOn_dependencies value _ params first second nested none none h,
    q.possibleOn_dependencies value _ params first second nested none none h]

include h in
/-- For every query and nested index, let two scan frames agree on
{name}`Resolved.Query.dependencies`. For any plan, profile, connection,
target, time, index, bindings and alternative, {name}`SchemaPlan.finish`
returns the same error or the same full schema execution with either
frame. There is no conclusion when the frames disagree.
Proof sketch: rewrite the only frame-dependent observation using
{name}`Output.query_frame`. All publication steps use the same local state. -/
theorem SchemaPlan.finish_query_frame (p : SchemaPlan) (profile : Profile)
    (c : SchemaConnection) (target : Connection) (value : Int) (index : Nat)
    (params : List Value) (alt : StatementRun) :
    p.finish profile c target (.query q nested) value index params first alt =
    p.finish profile c target (.query q nested) value index params second alt := by
  simp only [SchemaPlan.finish, Output.query_frame q nested first second h]

/-- Given live handles with the same catalog in a slot and a successful
lookup there, equal {name}`RowLocation.read` results give equal tables. -/
private theorem live_table {s t : SqliteSystem} {id : Int} {a b : SqliteHandle}
    {slot : SchemaId} {u v : Database} {name : Identifier} {pos : Nat} {shape : CatalogTable}
    (sa : s.handles.lookup id = some a) (tb : t.handles.lookup id = some b)
    (au : a.session.state.database.get slot = some u) (bv : b.session.state.database.get slot = some v)
    (same : u.catalog = v.catalog)
    (found : u.catalog.findTable name = some (pos, shape))
    (rows : (RowLocation.mk (.live id slot) name).read s =
       (RowLocation.mk (.live id slot) name).read t) :
    u.table pos = v.table pos := by
  simp [RowLocation.read, sa, tb, au, bv, ←same, found] at rows
  simp only [Database.table_eq, ←same] at rows ⊢
  cases h : u.catalog.tableAt pos <;> simp [h] at rows ⊢
  exact rows

/-- When live handles share slot catalogs, resolving a current position
by name and agreeing on its rows implies equal {name}`TableRef.read` results.
Proof sketch: recover the image, object and successful lookup, use the
position check and recover both tables from their catalog and rows. -/
private theorem current_location {s t : SqliteSystem} {id : Int} {a b : SqliteHandle}
    (sa : s.handles.lookup id = some a) (tb : t.handles.lookup id = some b)
    (same : ∀ slot u, a.session.state.database.get slot = some u →
      ∃ v, b.session.state.database.get slot = some v ∧ u.catalog = v.catalog)
    {slot : SchemaId} {pos : Nat} {loc : RowLocation}
    (lookup : (do
      let db ← a.session.state.database.get slot
      let obj ← db.catalog[pos]?
      let (actual, _) ← db.catalog.findTable obj.name
      guard (actual == pos)
      return RowLocation.mk (.live id slot) obj.name) = some loc)
    (rows : loc.read s = loc.read t) :
    TableRef.read ⟨slot, pos⟩ a.session.state.database =
      TableRef.read ⟨slot, pos⟩ b.session.state.database := by
  cases au : a.session.state.database.get slot with
  | none => simp [au] at lookup
  | some u =>
    obtain ⟨v, bv, eq⟩ := same slot u au
    cases obj : u.catalog[pos]? with
    | none => simp [au, obj] at lookup
    | some ob =>
      cases found : u.catalog.findTable ob.name with
      | none => simp [au, obj, found] at lookup
      | some pair =>
        obtain ⟨actual, shape⟩ := pair
        by_cases hit : actual = pos
        · subst actual
          simp [au, obj, found, guard] at lookup
          subst loc
          simp [TableRef.read_eq, au, bv]
          exact live_table sa tb au bv eq found rows
        · simp [au, obj, found, guard, hit] at lookup; contradiction

/-- For every plan and pair of systems, suppose the given handle is
live in both and each slot of the first has the same catalog in the second.
The focus must exist on both sides, with one row list per catalog entry,
and both calls to {name}`scanFrame` must succeed. For any position where
{name}`SchemaPlan.scanLocation` succeeds on the first handle and
{name}`RowLocation.read` agrees between systems, {name}`Database.table`
at that position is equal in the two frames. If any premise fails there
is no conclusion. Extra slots in the second handle are unconstrained.
Proof sketch: for a position inside the focus, apply {name}`scanFrame_base`.
For a later position recover the current input and use {name}`scanFrame_input`.
In both cases the name lookup recovers the original position. -/
theorem SchemaPlan.scanLocation_agrees (p : SchemaPlan)
    {s t : SqliteSystem} {id : Int} {a b : SqliteHandle}
    (sa : s.handles.lookup id = some a) (tb : t.handles.lookup id = some b)
    (same : ∀ slot u, a.session.state.database.get slot = some u →
      ∃ v, b.session.state.database.get slot = some v ∧ u.catalog = v.catalog)
    {u v first second : Database}
    (au : a.session.state.database.get p.slot = some u)
    (bv : b.session.state.database.get p.slot = some v)
    (ua : u.rows.length = u.catalog.length) (va : v.rows.length = v.catalog.length)
    (sf : scanFrame p.inputs a.session.state.database u = .ok first)
    (tf : scanFrame p.inputs b.session.state.database v = .ok second)
    {pos : Nat} {loc : RowLocation} (lookup : p.scanLocation id a pos = some loc)
    (rows : loc.read s = loc.read t) :
    first.table pos = second.table pos := by
  obtain ⟨v', eq, len⟩ := same p.slot u au
  rw [bv] at eq
  cases eq
  by_cases small : pos < u.catalog.length
  · rw [scanFrame_base ua sf small, scanFrame_base va tf (len ▸ small)]
    have agree := current_location (slot := p.slot) (pos := pos) sa tb same
      (by simpa [SchemaPlan.scanLocation, au, small] using lookup) rows
    simpa [TableRef.read_eq, au, bv] using agree
  · cases ref : p.inputs[pos - u.catalog.length]? with
    | none => simp [SchemaPlan.scanLocation, au, small, ref] at lookup
    | some obj =>
      obtain ⟨origin, i⟩ := obj
      cases origin with
      | initial => simp [SchemaPlan.scanLocation, au, small, ref] at lookup
      | current owner =>
        have left := scanFrame_input ua sf ref
        have right := scanFrame_input va tf ref
        rw [← len] at right
        rw [Nat.add_sub_of_le (Nat.le_of_not_gt small)] at left right
        rw [left, right]
        apply current_location sa tb same _ rows
        simpa [SchemaPlan.scanLocation, au, small, ref] using lookup

/-- Each input of a successful traversal has its own output in the result. -/
private theorem mapM_mem {A B : Type} (f : A → Option B) (xs : List A) {ys : List B}
    (ok : xs.mapM f = some ys) : ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f a <;> rw [head] at ok
    · contradiction
    cases tail : xs.mapM f <;> rw [tail] at ok
    · contradiction
    cases ok
    intro x h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨_, List.mem_cons_self, head⟩
    obtain ⟨y, listed, someY⟩ := ih tail x mem
    exact ⟨y, List.mem_cons_of_mem _ listed, someY⟩

/-- For every plan with the specified query and nested index, take two
systems with the given live handle. Each slot in the first must have
the same catalog in the second. Both focused images must exist with
one row list per catalog entry, and both scans must succeed. Suppose
{name}`SchemaPlan.queryFootprint` on the first handle gives known reads
and no writes, and {name}`Footprint.Agrees` holds on those reads. Then
{name}`Resolved.QueryRead.Agrees` holds on the scan frames for every
dependency with no initial images. An empty dependency list imposes no
checks. There is no conclusion when the footprint is unknown or another
premise fails. Proof sketch: recover each successful physical lookup
from the traversal. Initial reads and pragmas cannot occur in a known
footprint. Apply {name}`SchemaPlan.scanLocation_agrees` to each current read. -/
theorem SchemaPlan.queryFootprint_agrees (p : SchemaPlan)
    {s t : SqliteSystem} {id : Int} {a b : SqliteHandle}
    (sa : s.handles.lookup id = some a) (tb : t.handles.lookup id = some b)
    (same : ∀ slot u, a.session.state.database.get slot = some u →
      ∃ v, b.session.state.database.get slot = some v ∧ u.catalog = v.catalog)
    {u v first second : Database}
    (au : a.session.state.database.get p.slot = some u)
    (bv : b.session.state.database.get p.slot = some v)
    (ua : u.rows.length = u.catalog.length) (va : v.rows.length = v.catalog.length)
    (sf : scanFrame p.inputs a.session.state.database u = .ok first)
    (tf : scanFrame p.inputs b.session.state.database v = .ok second)
    (stmt : p.statement = .query q nested)
    {reads : List ReadRequirement} (known : p.queryFootprint id a = .known reads [])
    (rows : (Footprint.known reads []).Agrees s t) :
    ∀ r ∈ q.dependencies nested, r.Agrees first second none none := by
  unfold SchemaPlan.queryFootprint at known
  split at known
  · contradiction
  simp only [stmt] at known
  generalize eq : ((q.dependencies nested).mapM _ : Option (List ReadRequirement)) = rs at known
  cases rs with
  | none => contradiction
  | some rs =>
    cases known
    intro r dep
    obtain ⟨y, listed, result⟩ := mapM_mem _ _ eq r dep
    cases r with
    | pragma | initial => contradiction
    | current i =>
      change ReadRequirement.layout <$> p.scanLocation id a i = some y at result
      cases lookup : p.scanLocation id a i <;> rw [lookup] at result
      · contradiction
      cases result
      exact p.scanLocation_agrees sa tb same au bv ua va sf tf lookup (rows _ listed)

open Belay.Core Belay.Core.Symbolic

/-- For every plan, query, nested index, profile, connection, target, time,
index and parameter list, fix any observer of {name}`SqlState.statementRun`
on the target state with no initial image and the connection databases
as companion images, and the function that applies
{name}`SchemaPlan.finish` to an alternative.
For every scan frame, the runs of that observer with the original frame
restored on return equal the runs extracted by {name}`Frame.extractResults`
at {name}`Resolved.Query.scanView` with that frame restored. This includes
empty sets, traces, gaps and divergence. The connection and target remain
fixed throughout. The result concerns the transient scan frame only.
Proof sketch: use {name}`Frame.readOnly_exact`. Equal views preserve the
run and every application of the finishing function by
{name}`SqlState.query_frame` and {name}`SchemaPlan.finish_query_frame`. -/
theorem SchemaPlan.scan_exact (p : SchemaPlan) (profile : Profile)
    (c : SchemaConnection) (target : Connection) (value : Int) (index : Nat)
    (params : List Value) {E G A : Type}
    (observe : StatementRun → (StatementRun → Except String SchemaExecution) → ND (Run Unit E G A)) :
    let read := fun frame => observe
      (target.state.statementRun value params (.query q nested) none frame (some c.state.database))
      (p.finish profile c target (.query q nested) value index params frame)
    (Frame.readOnly (q.scanView nested)).Exact (fun s => Frame.mapState (fun _ => s) <$> read s)
      (Frame.extractResults (q.scanView nested) read) := by
  intro read
  apply Frame.readOnly_exact
  intro first second eq
  have dep := (q.scanView_eq_iff nested first second).mp eq
  unfold read
  rw [SqlState.query_frame q nested first second dep,
    funext (SchemaPlan.finish_query_frame q nested first second dep p profile c target value index params)]

end Belay.Sqlite.Model
