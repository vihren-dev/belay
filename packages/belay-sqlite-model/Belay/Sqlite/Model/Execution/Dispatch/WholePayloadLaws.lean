module

public import Belay.Sqlite.Model.Execution.Dispatch.RebuildReadLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadTransferLaws
import Belay.Sqlite.Model.Catalog
import Belay.Sqlite.Model.Execution.Dispatch.AvoidsLaws
import Belay.Sqlite.Model.Bags
import all Belay.Sqlite.Model.Execution.Dispatch.ContinueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws

public section

set_option doc.verso true

/-! Every payload bag survives installation of a permutation product. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- Each valid witness stores exactly the pinned and free payloads,
including repetitions. Proof sketch: project the witness realization. -/
private theorem witness_bag (a : RowAssignment) (valid : a.Valid) :
    (a.witness.map Row.values).Perm (a.pins.map Prod.snd ++ a.pool) := by
  simpa only [List.map_map, Function.comp_def] using (RowAssignment.witness_realizes valid).payloads

/-- For every list of valid permutation components and each change of
a realized patch, the old and new payload bags agree. Proof sketch:
the component keeps the pins and permutes just the free payloads. -/
theorem LayoutAssignment.values_perm {gs : List RowGroup} {patch : LayoutAssignment}
    (valid : ∀ g ∈ gs, g.assignment.Valid)
    (real : Realizes (gs.map SqliteComponent.permutation) patch)
    (x : LayoutChange) (mem : x ∈ patch) :
    (x.before.map Row.values).Perm (x.after.map Row.values) := by
  induction gs generalizing patch with
  | nil => cases real; contradiction
  | cons g gs ih =>
    obtain ⟨a, b, ⟨pool, p, rfl⟩, later, rfl⟩ := real
    rcases List.mem_append.mp mem with hit | rest
    · obtain ⟨loc, _, rfl⟩ := List.mem_map.mp hit
      have v := valid g (by simp)
      have next : (Bags.Assignment.mk g.assignment.slots pool g.assignment.pins).Valid :=
        v.permute_pool p
      exact (witness_bag _ v).trans ((p.symm.append_left _).trans (witness_bag _ next).symm)
    · exact ih (fun y hy => valid y (.tail _ hy)) later rest

/-- For any well-formed permutation product, every realized patch
preserves the payload bag of each readable location. This holds for
live, durable and saved images. An unreadable location gives no claim.
Proof sketch: disjoint addresses preserve a read directly. At a shared
address the selected change supplies a permutation of the original
payloads, so empty row lists also stay empty. -/
theorem RowLocation.install_bag {s : SqliteSystem} {gs : List RowGroup}
    {patch : LayoutAssignment} (wf : WellFormed (gs.map SqliteComponent.permutation) s)
    (real : Realizes (gs.map SqliteComponent.permutation) patch)
    (loc : RowLocation) {rows : List Row} (read : loc.read s = some rows) :
    ∃ ys, loc.read (install (lookup patch) s) = some ys ∧
      (rows.map Row.values).Perm (ys.map Row.values) := by
  by_cases away : ∀ x ∈ patch, loc.address ≠ x.location.address
  · exact ⟨_, (loc.read_install_of_disjoint s patch away).symm.trans read, .refl _⟩
  obtain ⟨x, hit⟩ := Classical.not_forall.mp away
  obtain ⟨mem, eq⟩ := Classical.not_imp.mp hit
  have same := Classical.not_not.mp eq
  have valid : ∀ g ∈ gs, g.assignment.Valid := by
    intro g m
    have ok := wf.1 _ (List.mem_map_of_mem (f := SqliteComponent.permutation) m)
    exact ok.1
  have perm := values_perm valid real x mem
  obtain ⟨t, ok⟩ := rebuild_exists wf real
  unfold rebuild at ok
  split at ok
  · rename_i good
    have before := eq_of_beq (List.all_eq_true.mp good.2 x mem)
    rw [read_address same, before] at read
    cases read
    refine ⟨_, ?_, perm⟩
    rw [read_address same]
    apply RowLocation.read_install s _ _ before (lookup_at good.1 mem)
    intro empty
    have len := perm.length_eq
    simpa [empty] using len.symm
  · contradiction

/-- For any active program and well-formed permutation product, suppose
a physical table reference names a schema with a catalog lookup at the
specified position. Every realized patch keeps a table there with the
same bag of payloads. Missing tables and ambiguous catalog lookups that
select another position give no conclusion. Proof sketch: recover the
original handle and apply the location law to the live image. The catalog
lookup selects the same position after installation. -/
theorem TableRef.install_bag {s : SqliteSystem} {gs : List RowGroup}
    {patch : LayoutAssignment} (wf : WellFormed (gs.map SqliteComponent.permutation) s)
    (real : Realizes (gs.map SqliteComponent.permutation) patch)
    {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    {db : Database} {ref : TableRef} {name : Identifier} {shape : CatalogTable}
    (schema : h.session.state.database.get ref.schema = some db)
    (named : db.catalog.findTable name = some (ref.position, shape))
    {a : Table} (left : ref.read h.session.state.database = some a) :
    ∃ b, ref.read (onConnection (lookup patch) id h.session).state.database = some b ∧
        (a.rows.map Row.values).Perm (b.rows.map Row.values) := by
  obtain ⟨prior, present, original⟩ := SqliteSystem.active_database active
  have table : db.table ref.position = some a := by
    simpa [TableRef.read_eq, schema] using left
  let loc : RowLocation := ⟨.live id ref.schema, name⟩
  have current : loc.read s = some a.rows := by
    simp [loc, RowLocation.read, present, original, schema, named, table]
  obtain ⟨rows, changed, perm⟩ := loc.install_bag wf real current
  let next := database (lookup patch) (.live id ref.schema) db
  have same : next.catalog.findTable name = some (ref.position, shape) := named
  have get := next.table_of_findTable _ _ _ same
  have atSlot : (onConnection (lookup patch) id h.session).state.database.get ref.schema = some next := by
    simp only [onConnection, get_schemas, schema]
    rfl
  refine ⟨_, by rw [TableRef.read_eq, atSlot]; exact get, ?_⟩
  have eq : next.rows.getD ref.position [] = rows := by
    simpa [loc, RowLocation.read, lookup_install, present, onHandle, onConnection,
      get_schemas, original, schema, show database (lookup patch) (.live id ref.schema) db = next from rfl,
      same, get] using changed
  rw [← eq] at perm
  exact perm

end Belay.Sqlite.Model
