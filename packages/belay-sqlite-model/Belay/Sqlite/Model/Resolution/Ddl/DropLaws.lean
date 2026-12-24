module

public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Resolution.Ddl.Drops
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions

public section

set_option doc.verso true

/-! The resolution laws of DROP TABLE, DROP VIEW and DROP INDEX: each changes the catalog
by one {name}`Belay.Sqlite.Model.CatalogStep`, and the catalog after it is the catalog change of its resolved
statement. The script-level catalog-name uniqueness and resolver-certificate laws use these
results for each statement. -/

namespace Belay.Sqlite.Model

/-- For every successful DROP TABLE resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: split the resolver branches. A prepare error keeps the catalog by
{name}`CatalogStep.same`. A resolved drop removes the statement's positions by
{name}`CatalogStep.remove`. -/
theorem resolveDropTable_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- For every successful DROP INDEX resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: split the resolver branches. A prepare error keeps the catalog by
{name}`CatalogStep.same`. A resolved drop removes the statement's positions by
{name}`CatalogStep.remove`. The restriction branch cannot resolve successfully. -/
theorem resolveDropIndex_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- For every successful resolution of DROP TABLE, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: every branch returns the input catalog with a prepare
error, or a drop with {name}`Catalog.drop` of its positions. -/
theorem resolveDropTable_applyCatalog (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful resolution of DROP INDEX, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: as for DROP TABLE. -/
theorem resolveDropIndex_applyCatalog (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful DROP VIEW resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: split the resolver branches. A prepare error keeps the catalog by
{name}`CatalogStep.same`. A resolved drop removes the statement's positions by
{name}`CatalogStep.remove`. -/
theorem resolveDropView_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropView catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- Every successful DROP VIEW resolution gives the catalog change of its
resolved statement, which is not transaction control. Proof sketch: each branch
returns a prepare error or a drop with exactly its removed positions. -/
theorem resolveDropView_applyCatalog (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropView catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | cases ok

/-! The positions of a DROP (ADR 0022, D3, slice 4): the positions that {lit}`Catalog.tableObjects` gives
for a table, and the position of an index or a trigger alone, meet {lit}`Catalog.DropClosed`. The
lemmas here tell which objects the list of {lit}`Catalog.tableObjects` holds. -/

/-- For every catalog, table position, place, object and index: if the object at the place is an
index of the table at the position, the place is in {name}`Catalog.tableObjects` of the position.
Proof sketch: the place is in the filtered list of numbered objects, and the filter keeps the index. -/
theorem Catalog.mem_tableObjects_index {catalog : Catalog} {position place : Nat} {object : CatalogObject}
    {found : CatalogIndex} (atPlace : catalog[place]? = some object) (entry : object.entry = .index found)
    (same : found.table = position) : place ∈ catalog.tableObjects position := by
  unfold Catalog.tableObjects
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(object, place),
    List.mem_zipIdx_iff_getElem?.mpr atPlace, ?_⟩)
  simp [entry, same]

/-- For every catalog, table position, place, object and trigger: if the object at the place is a
persistent trigger whose table has the same name as the object at the position, the place is in
{name}`Catalog.tableObjects` of the position. Proof sketch: the place is in the filtered list of numbered
objects, and the filter keeps the trigger. -/
theorem Catalog.mem_tableObjects_trigger {catalog : Catalog} {position place : Nat} {object owner : CatalogObject}
    {found : CatalogTrigger} (atPlace : catalog[place]? = some object) (entry : object.entry = .trigger found)
    (persistent : found.temporary = false) (atPosition : catalog[position]? = some owner) (same : found.table.sameName owner.name = true) :
    place ∈ catalog.tableObjects position := by
  unfold Catalog.tableObjects
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(object, place),
    List.mem_zipIdx_iff_getElem?.mpr atPlace, ?_⟩)
  simp [entry, persistent, atPosition, same]

/-- For every catalog, table position and place in {name}`Catalog.tableObjects` of the position:
the place is the position, or every object of the catalog at the place has an entry that is no
table. Proof sketch: a place other than the first comes from the filtered list, and the filter
keeps no table. -/
theorem Catalog.entry_of_mem_tableObjects {catalog : Catalog} {position place : Nat}
    (member : place ∈ catalog.tableObjects position) :
    place = position ∨ ∀ object table, catalog[place]? = some object → object.entry ≠ .table table := by
  unfold Catalog.tableObjects at member
  rcases List.mem_cons.mp member with same | later
  · exact Or.inl same
  · right
    intro object table atPlace entry
    obtain ⟨⟨original, index⟩, inside, kept⟩ := List.mem_filterMap.mp later
    have located := List.mem_zipIdx_iff_getElem?.mp inside
    simp only at located
    cases kept' : original.entry with
    | table _ | view _ => simp [kept'] at kept
    | index found =>
      simp only [kept'] at kept
      split at kept <;> try (cases kept; done)
      cases kept
      rw [atPlace] at located
      cases located
      simp [kept'] at entry
    | trigger found =>
      simp only [kept'] at kept
      split at kept <;> try (cases kept; done)
      cases kept
      rw [atPlace] at located
      cases located
      simp [kept'] at entry

/-- For every valid catalog, name and table that {name}`Catalog.findTable` finds at a position:
the positions of {name}`Catalog.tableObjects` meet {name}`Catalog.DropClosed`. Proof sketch: the
table of a kept index and the table of a kept trigger are tables. The list holds the position
of the dropped table and positions of indexes and triggers, so these tables are not in it
({name}`Catalog.mem_tableObjects_index`, {name}`Catalog.mem_tableObjects_trigger`,
{name}`Catalog.entry_of_mem_tableObjects`). -/
theorem Catalog.DropClosed.table {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {name : Identifier} {position : Nat} {table : CatalogTable}
    (found : catalog.findTable name = some (position, table)) :
    catalog.DropClosed (catalog.tableObjects position) := by
  refine Catalog.DropClosed.of_kept (fun place object index atPlace entry notIn member => ?_)
    (fun place object trigger atPlace entry notIn persistent target owner hfind member => ?_)
  · obtain ⟨_, _, atTable, tableEntry⟩ := valid.indexTable atPlace entry
    rcases Catalog.entry_of_mem_tableObjects member with same | other
    · exact notIn (Catalog.mem_tableObjects_index atPlace entry same)
    · exact other _ _ atTable tableEntry
  · obtain ⟨object', atTarget, targetEntry, folded⟩ := Catalog.findTable_some catalog _ target owner hfind
    rcases Catalog.entry_of_mem_tableObjects member with same | other
    · subst same
      exact notIn (Catalog.mem_tableObjects_trigger atPlace entry persistent atTarget
        (by simp [Identifier.sameName_eq, folded]))
    · exact other _ _ atTarget targetEntry

/-! DROP gives a valid catalog (ADR 0022, D3, slice 4): when the resolver of a script drops the
objects of a valid catalog, the catalog stays valid. DROP TABLE drops the positions of
{lit}`Catalog.tableObjects`, and DROP INDEX and DROP TRIGGER drop one position that holds no table. -/

/-- For every catalog, name and position: if {name}`Catalog.findIndex` gives the position, the object
of the catalog at the position is an index. Proof sketch: the result comes from {name}`Catalog.find`, and
{name}`Catalog.object_of_find` gives the object at the position. -/
theorem Catalog.findIndex_some {catalog : Catalog} {name : Identifier} {position : Nat}
    (found : catalog.findIndex name = some position) :
    ∃ object index, catalog[position]? = some object ∧ object.entry = .index index := by
  unfold Catalog.findIndex at found
  split at found <;> try contradiction
  rename_i place object index hfind
  cases found
  exact ⟨_, index, Catalog.object_of_find hfind, rfl⟩

/-- For every valid catalog and successful resolution of DROP TABLE, the catalog after the resolution is
valid. Proof sketch: a prepare error and a DROP of nothing return the catalog (a drop of no position
meets {name}`Catalog.DropClosed.nil`). The drop of a table meets {name}`Catalog.DropClosed.table`. -/
theorem resolveDropTable_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) : after.Valid limits := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok; exact valid.drop (Catalog.DropClosed.table valid (by assumption)))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP INDEX, the catalog after the resolution is
valid. Proof sketch: a prepare error returns the catalog, and a DROP of nothing meets
{name}`Catalog.DropClosed.nil`. The drop of an index meets {name}`Catalog.DropClosed.single`, because the
object at the position is an index ({name}`Catalog.findIndex_some`). -/
theorem resolveDropIndex_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) : after.Valid limits := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok
       obtain ⟨object, index, atPosition, entry⟩ := Catalog.findIndex_some (by assumption)
       exact valid.drop (Catalog.DropClosed.single valid atPosition (by simp [entry])))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP TRIGGER, the catalog after the resolution is
valid. Proof sketch: a prepare error returns the catalog, and a DROP of nothing meets
{name}`Catalog.DropClosed.nil`. The drop of a trigger meets {name}`Catalog.DropClosed.single`, because the
object at the position is a trigger ({name}`Catalog.findTrigger_some`). -/
theorem resolveDropTrigger_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) : after.Valid limits := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findTrigger_some (by assumption)
       exact valid.drop (Catalog.DropClosed.single valid atPosition (by simp [entry])))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP TABLE to a drop of positions, the positions
meet {name}`Catalog.DropClosed`: the drop keeps the table of every index and trigger that it keeps. From it
{name}`Catalog.DropClosed.dropCondition` gives {name}`Catalog.DropCondition`. Proof sketch: split every
branch of the resolver. A prepare error is no drop, a DROP of nothing meets
{name}`Catalog.DropClosed.nil`, and the drop of a table meets {name}`Catalog.DropClosed.table`. -/
theorem resolveDropTable_closed (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (positions : List Nat) (valid : catalog.Valid limits)
    (ok : resolveDropTable catalog name ifExists = .ok (.drop positions, after)) : catalog.DropClosed positions := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok; exact Catalog.DropClosed.table valid (by assumption))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP INDEX to a drop of positions, the positions
meet {name}`Catalog.DropClosed`. Proof sketch: as for {name}`resolveDropTable_closed`; the drop of an index
meets {name}`Catalog.DropClosed.single`. -/
theorem resolveDropIndex_closed (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (positions : List Nat) (valid : catalog.Valid limits)
    (ok : resolveDropIndex catalog name ifExists = .ok (.drop positions, after)) : catalog.DropClosed positions := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, index, atPosition, entry⟩ := Catalog.findIndex_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP TRIGGER to a drop of positions, the positions
meet {name}`Catalog.DropClosed`. Proof sketch: as for {name}`resolveDropTable_closed`; the drop of a trigger
meets {name}`Catalog.DropClosed.single`. -/
theorem resolveDropTrigger_closed (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (positions : List Nat) (valid : catalog.Valid limits)
    (ok : resolveDropTrigger catalog name ifExists = .ok (.drop positions, after)) : catalog.DropClosed positions := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findTrigger_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | (cases ok; done)

/-- Every DROP VIEW resolution from a valid catalog leaves a valid catalog.
Proof sketch: errors keep the input, and a successful drop removes no table,
so {name}`Catalog.DropClosed.single` preserves every index and trigger target. -/
theorem resolveDropView_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropView catalog name ifExists = .ok (statement, after)) : after.Valid limits := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findView_some (by assumption)
       exact valid.drop (Catalog.DropClosed.single valid atPosition (by simp [entry])))
    | cases ok

end Belay.Sqlite.Model
