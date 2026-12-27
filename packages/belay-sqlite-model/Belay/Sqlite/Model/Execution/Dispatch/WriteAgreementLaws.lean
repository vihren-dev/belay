module

public import Belay.Sqlite.Model.Execution.Dispatch.QueryFrameLaws
public import Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
public import Belay.Sqlite.Model.Execution.Dispatch.WriteFootprint
public import Belay.Sqlite.Model.Mutation.Exec
public import Belay.Sqlite.Model.Execution.Dispatch.AvoidsLaws
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.ReadTransferLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.WriteFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFrameLaws

public section

set_option doc.verso true

/-! Physical agreement for plain UPDATE and DELETE across scan frames. -/

namespace Belay.Sqlite.Model

/-- For every plain write and two live handles at the same ID, suppose
preparation leaves the first handle's databases unchanged, the second
has the same catalog in each original slot, and both aligned targets
scan successfully. If {name}`writeFootprint` is known and the systems
agree on its reads, the target tables agree both locally and in the
frames, and all nested queries agree without initial images. With no
nested queries the target condition still applies.

Proof sketch: the head requirement identifies a local table. Apply
{name}`scanLocation_agrees` to it and each nested read. The traversal
rejects initial reads and pragmas. Use {name}`Resolved.Query.dependencies_iff`
for each nested query. -/
theorem SchemaPlan.writeFootprint_agrees (p : SchemaPlan)
    {s t : SqliteSystem} {id : Int} {a b h : SqliteHandle}
    (sa : s.handles.lookup id = some a) (tb : t.handles.lookup id = some b)
    (live : a.session.state.database = h.session.state.database)
    (same : ∀ slot u, a.session.state.database.get slot = some u →
      ∃ v, b.session.state.database.get slot = some v ∧ u.catalog = v.catalog)
    {u v first second : Database}
    (au : a.session.state.database.get p.slot = some u)
    (bv : b.session.state.database.get p.slot = some v)
    (ua : u.rows.length = u.catalog.length) (va : v.rows.length = v.catalog.length)
    (sf : scanFrame p.inputs a.session.state.database u = .ok first)
    (tf : scanFrame p.inputs b.session.state.database v = .ok second)
    {pos : Nat} {subs : List Resolved.Query}
    (shape : p.statement.plainWrite = some (pos, subs.flatMap fun q => q.dependencies []))
    {reads : List ReadRequirement} {writes : List RowLocation}
    (known : p.writeFootprint id h s = .known reads writes)
    (rows : (Footprint.known reads writes).Agrees s t) :
    u.table pos = v.table pos ∧ first.table pos = second.table pos ∧
      ∀ sub ∈ subs, sub.Agrees first second none none := by
  have loc : ∀ i, p.scanLocation id h i = p.scanLocation id a i := by
    intro i
    simp only [SchemaPlan.scanLocation, live]
  simp only [SchemaPlan.writeFootprint, shape, ← live, au, Id.run, loc] at known
  split at known
  · contradiction
  split at known
  · contradiction
  rename_i inside
  have bound : pos < u.catalog.length := Nat.lt_of_not_ge inside
  split at known
  · rename_i target lookup
    split at known
    · rename_i deps found
      cases known
      have agree := p.scanLocation_agrees sa tb same au bv ua va sf tf lookup
        (rows _ List.mem_cons_self)
      obtain ⟨v',eq,len⟩ := same p.slot u au
      rw [bv] at eq
      cases eq
      refine ⟨?_, agree, ?_⟩
      · rwa [scanFrame_base ua sf bound, scanFrame_base va tf (len ▸ bound)] at agree
      intro sub mem
      refine ((sub.dependencies_iff [] first second none none).mp ?_).1
      intro r dep
      obtain ⟨y, listed, result⟩ := mapM_mem _ _ found r (List.mem_flatMap.mpr ⟨sub, mem, dep⟩)
      cases r with
      | pragma | initial => contradiction
      | current i =>
        change ReadRequirement.layout <$> p.scanLocation id a i = some y at result
        cases whereAt : p.scanLocation id a i <;> rw [whereAt] at result
        · contradiction
        cases result
        exact p.scanLocation_agrees sa tb same au bv ua va sf tf whereAt
          (rows _ (List.mem_cons_of_mem _ listed))
    · contradiction
  · contradiction

open LayoutAssignment

/-- For any plain write with a known footprint, a focused database and
a catalog object at the target, the written locations are exactly
{name}`SqliteSystem.copyLocations` for that object's name. In particular
the live target belongs to the write set even without a backing file.
Proof sketch: the local position check forces focus lookup and recovers
the same name. Each publication branch includes the live slot. -/
theorem SchemaPlan.writeFootprint_target (p : SchemaPlan)
    {s : SqliteSystem} {id : Int} {h : SqliteHandle} {u : Database} {pos deps reads writes}
    (shape : p.statement.plainWrite = some (pos, deps))
    (au : h.session.state.database.get p.slot = some u)
    (known : p.writeFootprint id h s = .known reads writes)
    {obj : CatalogObject} (hit : u.catalog[pos]? = some obj) :
    writes = s.copyLocations id h p.slot obj.name ∧ RowLocation.mk (.live id p.slot) obj.name ∈ writes := by
  simp only [SchemaPlan.writeFootprint, shape, au, Id.run] at known
  split at known
  · contradiction
  split at known
  · contradiction
  rename_i inside
  have bound : pos < u.catalog.length := Nat.lt_of_not_ge inside
  split at known
  · rename_i target lookup
    split at known
    · cases known
      have name : target.name = obj.name := by
        simp only [scanLocation, au, bound, ↓reduceIte, Option.bind_some, bind, hit] at lookup
        cases found : u.catalog.findTable obj.name with
        | none => simp [found] at lookup
        | some pair =>
          obtain ⟨index,shape⟩ := pair
          by_cases eq : index = pos
          · simp [found, guard, eq] at lookup
            subst target
            rfl
          · simp [found, guard, eq] at lookup
            contradiction
      rw [name]
      refine ⟨rfl, ?_⟩
      simp only [SqliteSystem.copyLocations, Id.run]
      split
      · split <;> exact List.mem_cons_self
      · exact List.mem_cons_self
    · contradiction
  · contradiction

/-- For any plain write with an unchanged live database family after
preparation, a successful focus and an aligned, successful scan, assume
the known footprint clears the permutation groups of the components.
Every realized installation misses the destination and admits a scan
whose target and nested queries agree with the original. Unknown
footprints and components without a group projection give no guarantee.

Proof sketch: {name}`Footprint.agrees_install_of_clears` protects the
target and preserves physical reads. Transfer the scan across unchanged
catalogs and apply {name}`writeFootprint_agrees` to the stored handles. -/
theorem SchemaPlan.installed_write_dependencies (p : SchemaPlan)
    {s : SqliteSystem} {id : Int} {a h : SqliteHandle} {target : Connection}
    {pos : Nat} {subs : List Resolved.Query} {first reads writes}
    {cs : List SqliteComponent} {groups : List RowGroup} {xs : LayoutAssignment}
    (stored : s.handles.lookup id = some a)
    (live : a.session.state.database = h.session.state.database)
    (shape : p.statement.plainWrite = some (pos, subs.flatMap fun q => q.dependencies []))
    (focus : h.session.focus p.slot = some target)
    (aligned : target.state.database.rows.length = target.state.database.catalog.length)
    (scan : scanFrame p.inputs h.session.state.database target.state.database = .ok first)
    (known : p.writeFootprint id h s = .known reads writes)
    (onlyGroups : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (away : (Footprint.known reads writes).clears groups = true) (real : Realizes cs xs) :
    let f := lookup xs
    (∀ obj, target.state.database.catalog[pos]? = some obj → f (.live id p.slot) obj.name = none) ∧
    ∃ second, scanFrame p.inputs (onConnection f id h.session).state.database
        (onFocus f id p.slot target).state.database = .ok second ∧
      first.table pos = second.table pos ∧
      ∀ sub ∈ subs, sub.Agrees first second none none := by
  let f := lookup xs
  obtain ⟨rows, absent⟩ := Footprint.agrees_install_of_clears s onlyGroups away real
  have found := focus_get focus
  refine ⟨fun obj hit => absent _ (p.writeFootprint_target shape found known hit).2, ?_⟩
  let v := database f (.live id p.slot) target.state.database
  have installed : (install f s).handles.lookup id = some (onHandle f id a) := by
    rw [lookup_install, stored]; rfl
  have same : ∀ slot u, a.session.state.database.get slot = some u →
      ∃ w, (onHandle f id a).session.state.database.get slot = some w ∧ u.catalog = w.catalog := by
    intro slot u hit
    exact ⟨database f (.live id slot) u, by simp only [onHandle, onConnection, get_schemas, hit]; rfl, rfl⟩
  have firstAt : a.session.state.database.get p.slot = some target.state.database := live ▸ found
  have nextAt : (onHandle f id a).session.state.database.get p.slot = some v := by
    simp only [onHandle, onConnection, get_schemas, firstAt]
    rfl
  have scan' : scanFrame p.inputs a.session.state.database target.state.database = .ok first := by
    rwa [live]
  obtain ⟨second, other⟩ := scanFrame_transfer same (u := target.state.database) (v := v) rfl scan'
  have len : v.rows.length = v.catalog.length := by simpa [v, database] using aligned
  refine ⟨second, ?_, (p.writeFootprint_agrees stored installed live same
    firstAt nextAt aligned len scan' other shape known rows).2⟩
  simpa only [onHandle, onConnection, live, onFocus, v] using other

end Belay.Sqlite.Model
