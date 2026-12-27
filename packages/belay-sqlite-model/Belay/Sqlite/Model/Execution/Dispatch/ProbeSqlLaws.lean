module

public import Belay.Sqlite.Model.Execution.Dispatch.MultiSearchLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PointTransferLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PointSlotLaws
public import Belay.Sqlite.Model.Execution.Dispatch.WholePayloadLaws
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.ProbeProductLaws
import all Belay.Sqlite.Model.Execution.Dispatch.MultiSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws

public section

set_option doc.verso true

/-! A selected point remains fixed when the remaining row choices vary. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

namespace RowGroup

/-- Under any realized permutation product, any selected factor supplies
the replacement for each of its locations. Proof sketch: split the
product at that factor and take the corresponding change in its patch. -/
private theorem selected_change {left right : List RowGroup} {g : RowGroup}
    {patch : LayoutAssignment} (real : Realizes (components (left ++ g :: right)) patch)
    {loc : RowLocation} (member : loc ∈ g.locations) :
    ∃ pool, pool.Perm g.assignment.pool ∧
      LayoutChange.mk loc g.assignment.witness
        (RowAssignment.witness {g.assignment with pool}) ∈ patch := by
  simp only [components, List.map_append, List.map_cons] at real
  obtain ⟨xs, _, _, ⟨_, ys, ⟨pool, mem, rfl⟩, _, rfl⟩, rfl⟩ := (realize_append ..).mp real
  exact ⟨pool, mem, List.mem_append_right xs (List.mem_append_left ys
    (List.mem_map_of_mem member))⟩

/-- For a stable well-formed product of permutation groups, take any
selected group and one of its locations. Every installation admitted
by the pending factors leaves there the witness of some permutation of
the selected group's residual pool. Determined factors and empty pools
also qualify. An invalid product or unlisted address gives no conclusion.

Proof sketch: restore the determined factors using stability. Select
the patch at the given location in the resulting full product. The
read law uses the fact that permuting payloads preserves emptiness. -/
theorem afterProbe_rows {left right : List RowGroup} {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    {patch : LayoutAssignment} (real : Realizes (g.afterProbe left right) patch)
    {loc : RowLocation} (member : loc ∈ g.locations) :
    ∃ pool, pool.Perm g.assignment.pool ∧ loc.read (install (lookup patch) s) =
      some (RowAssignment.witness {g.assignment with pool}) := by
  have idle := idle_of_stable (stable g (by simp))
  have retained := wf_sub wf (List.filter_sublist (p := pending))
  have fixed : ∀ a ∈ (left ++ g :: right).filter pending, a.Stable s :=
    fun a m => stable a (List.mem_filter.mp m).1
  have rep := (normal retained fixed idle _).mpr ⟨patch, real, rfl⟩
  have full := (filtering wf stable idle _).mp rep
  obtain ⟨xs, valid, eq⟩ := (normal wf stable idle _).mp full
  obtain ⟨pool, perm, chosen⟩ := selected_change valid member
  refine ⟨pool, perm, ?_⟩
  rw [← eq]
  obtain ⟨nd, ok⟩ := (wf_iff ..).mp wf
  have inputs := (ok g (by simp)).2.2 loc member
  have unique := (realized_addresses valid).symm ▸ nd
  apply RowLocation.read_install s _ _ inputs (lookup_at unique chosen)
  intro empty
  have len := (values_perm (fun a m => (ok a m).1) valid _ chosen).length_eq
  simpa [empty] using len.symm

end RowGroup

/-- For any active call and a table reference that resolves by name to
its given position in a live schema, a successful table lookup reads
the same rows as the corresponding physical location. The same holds
after every installation for each successful post-install lookup.
No conclusion applies if the call, schema or name lookup fails.

Proof sketch: select the original handle before preparation, then use
the same catalog position on both sides. Installation updates row data
only and preserves all catalog lookups. -/
private theorem live_read {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    {db : Database} {ref : TableRef} {name : Identifier} {shape : CatalogTable}
    (schema : h.session.state.database.get ref.schema = some db)
    (named : db.catalog.findTable name = some (ref.position, shape)) :
    let loc : RowLocation := ⟨.live id ref.schema, name⟩
    (∀ a, ref.read h.session.state.database = some a → loc.read s = some a.rows) ∧
    ∀ f b, ref.read (onConnection f id h.session).state.database = some b →
      loc.read (install f s) = some b.rows := by
  obtain ⟨prior, present, original⟩ := SqliteSystem.active_database active
  constructor
  · intro a left
    have table : db.table ref.position = some a := by simpa [TableRef.read_eq, schema] using left
    simp [RowLocation.read, present, original, schema, named, table]
  · intro f b right
    let next := database f (.live id ref.schema) db
    have table : next.table ref.position = some b := by
      simpa [TableRef.read_eq, onConnection, get_schemas, schema, next] using right
    have same : next.catalog.findTable name = some (ref.position, shape) := named
    simp [RowLocation.read, lookup_install, present, onHandle, onConnection,
      get_schemas, original, schema, show database f (.live id ref.schema) db = next from rfl,
      same, table]

/-- Consider a probe in a stable well-formed permutation product, with
an active call on that probe. Its table reference resolves by name at a
location of the selected group. Suppose every payload there has the
given width. Then every realized pending patch leaves a table with
that width in all rows and at most one matching row, unchanged at the signed key
if the witness has at most one matching row and every residual pool
permutation preserves those rows. This applies
also to absent keys. No conclusion follows for a failed premise.

Proof sketch: the payload bag preserves widths. The selected location
gives the original witness, and installation gives a residual witness.
Transport their agreement at the key to the physical table. -/
theorem TableRef.afterProbe_key {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    {left right : List RowGroup} {g : RowGroup}
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    {db : Database} {ref : TableRef} {name : Identifier} {shape : CatalogTable}
    (schema : h.session.state.database.get ref.schema = some db)
    (named : db.catalog.findTable name = some (ref.position, shape))
    (member : RowLocation.mk (.live id ref.schema) name ∈ g.locations)
    {a : Table} (table : ref.read h.session.state.database = some a)
    {width : Nat} (wide : ∀ r ∈ a.rows, r.values.length = width)
    {k : Int} (short : (ReadRequirement.atKey k g.assignment.witness).length ≤ 1)
    (fixed : ∀ pool, pool.Perm g.assignment.pool →
      ReadRequirement.atKey k (RowAssignment.witness {g.assignment with pool}) =
        ReadRequirement.atKey k g.assignment.witness)
    {patch : LayoutAssignment} (real : Realizes (g.afterProbe left right) patch) :
    (ReadRequirement.atKey k a.rows).length ≤ 1 ∧
    ∃ b, ref.read (onConnection (lookup patch) id h.session).state.database = some b ∧
      (∀ r ∈ b.rows, r.values.length = width) ∧
      ReadRequirement.atKey k a.rows = ReadRequirement.atKey k b.rows := by
  have retained := RowGroup.wf_sub wf (List.filter_sublist (p := RowGroup.pending))
  obtain ⟨b, found, perm⟩ := TableRef.install_bag retained real active schema named table
  obtain ⟨start, finish⟩ := live_read active schema named
  have prior := ((RowGroup.wf_iff ..).mp wf).2 g (by simp) |>.2.2 _ member
  have before := Option.some.inj ((start _ table).symm.trans prior)
  obtain ⟨values, order, after⟩ := RowGroup.afterProbe_rows wf stable real member
  have rows := Option.some.inj ((finish _ _ found).symm.trans after)
  refine ⟨by rwa [before], b, found, ?_, by rw [before, rows, fixed _ order]⟩
  intro r hit
  obtain ⟨row, m, eq⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem hit))
  rw [← eq, wide row m]


/-- For every active query over a stable, well-formed product of
permutations, assume the disjoint path declines, the point plan skips
the entire prefix before selecting a group, and enumeration succeeds.
The single unconditional inner rowid source has no subqueries, compound
or parameterized window. Its filter recognizes the selected slot using
the indicated payload width.

For each listed probe require an active program for that same query, a
ready scan with known time and counters, successful focus on an aligned
database, valid slots, journal admission, local read publication, and no
global check or private edit. The requested table must be a focused or
appended current operand at one live location of the selected group,
with its name resolving to the specified position and all its rows of
the indicated width. Each recorded call must return one complete reply
and successor, without extra or gap executions, and leave the retained
product well formed there.

Then for every answer and target, {name}`RowCandidate.search` represents
this pair exactly when a represented input reports it under the same
{name}`SqliteSystem.recordedCall`. A failed premise gives no guarantee.
This includes an incomplete enumeration or a nonlocal read.

Proof sketch: recover the signed filter and the unique or absent match
for each probe. Rebase the product on that probe and preserve the selected
key through every remaining assignment. Apply the ordinary point transfer
law, then the exact product search theorem. -/
theorem RowCandidate.search_product_sql (s : SqliteSystem) (left right : List RowGroup)
    (g : RowGroup) {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q [])
    (touch : ((p.livePlan h).queryFootprint id h).avoids (left ++ g :: right) = false)
    (selected : (p.livePlan h).pointRead? id h s (left ++ g :: right) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes))
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    {pos width : Nat}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (slot : q.pointSlot params width = some k)
    (plain : q.compound = none) (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (admit : ∀ x ∈ probes, ∃ h p target first value ref db name shape a reply t,
      x.1.activeProgram id key ctx sql = some (h, p) ∧
      (p.livePlan h).statement = .query q [] ∧
      SqliteSystem.journal (x.1.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
        (.query q []) = .proceed ∧
      h.session.focus (p.livePlan h).slot = some target ∧
      target.state.database.rows.length = target.state.database.catalog.length ∧
      (p.livePlan h).checkAll = false ∧
      statementClock clock index (.query q []) = some value ∧
      target.state.counters.firstUnknown (Resolved.Statement.query q []).counterReads = none ∧
      scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok first ∧
      (target.state.statementRun value params (.query q []) none first
        (some h.session.state.database)).ready = true ∧
      (p.livePlan h).privateEdit = none ∧ h.session.state.database.ValidSlots ∧
      ((pos < target.state.database.catalog.length ∧ (ref : TableRef) = ⟨(p.livePlan h).slot, pos⟩) ∨
        ∃ i, pos = target.state.database.catalog.length + i ∧
          (p.livePlan h).inputs[i]? = some ⟨.current ref.schema, ref.position⟩) ∧
      h.session.state.database.get ref.schema = some db ∧
      db.catalog.findTable name = some (ref.position, shape) ∧
      RowLocation.mk (.live id ref.schema) name ∈ x.2.locations ∧
      ref.read h.session.state.database = some a ∧
      (∀ r ∈ a.rows, r.values.length = width) ∧
      (h.file = none ∨ h.session.state.snapshot.isSome ∨
        h.access = .unlocked ∧ p.wanted.main ≠ .reserved) ∧
      x.1.recordedCall id key ctx clock index sql params = (.continued reply t [], []) ∧
      WellFormed (x.2.afterProbe left right) t)
    (answer : Output) (next : SqliteSystem) :
    let cs := (left ++ g :: right).map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  apply search_product_exact s left right g active query touch selected clock index params budget
    skip keyed ok wf stable
  intro x hit
  obtain ⟨handle, program, target, first, value, ref, db, name, shape, a, reply, t,
    current, statement, access, focus, aligned, localOnly, time, counts, scan, ready, noEdit,
    valid, operand, schema, named, member, table, wide, reader, done, kept⟩ := admit x hit
  refine ⟨reply, t, done, kept, ?_⟩
  intro patch real
  have good := ((RowGroup.wf_iff ..).mp wf).2 g (by simp) |>.1
  let env := Resolved.statementContext value
    (target.state.counters.view (Resolved.Statement.query q []).counterReads) params first [] none
  have recognized : q.pointSlot env.parameters width = some k := by
    rwa [show env.parameters = params from Resolved.statementContext_parameters ..]
  obtain ⟨signed, _, probe, short, fixed⟩ := Resolved.Query.pointSlot_rows good recognized ok hit
  obtain ⟨start, stable'⟩ := RowGroup.rebased wf stable ok hit
  obtain ⟨one, b, found, width', same⟩ := TableRef.afterProbe_key current start stable' schema
    named member table wide short fixed real
  exact SqliteSystem.recordedCall_point (lookup patch) current clock index params statement
    access focus aligned localOnly time counts scan ready noEdit valid src probe plain limit offset
    operand table found wide width' one same reader done

end Belay.Sqlite.Model
