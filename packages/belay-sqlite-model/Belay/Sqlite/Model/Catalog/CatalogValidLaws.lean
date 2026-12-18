module

public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogObjects
import Belay.Sqlite.Model.Catalog.SupportedNameLaws
import Belay.Sqlite.Model.Catalog.CatalogStepLaws
import Belay.Sqlite.Model.Catalog.LookupBoundsLaws

public section

set_option doc.verso true

/-! Laws of {lit}`Catalog.Valid` that the resolver facts of slice 4 use (ADR 0022, D3): the
validity of a catalog as a statement about its names and its objects, and the validity of a
catalog with one object appended. -/

namespace Belay.Sqlite.Model

/-- For every limits, catalog, object of the catalog and valid catalog: the object is supported.
Proof sketch: the second part of {name}`Catalog.supported_iff`. -/
theorem Catalog.Valid.object {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {object : CatalogObject} (member : object ∈ catalog) : object.supported limits catalog = true :=
  ((Catalog.supported_iff limits catalog).mp valid).2 object member

/-- For every valid catalog, the folded names of its tables, views and indexes are unique. Proof sketch: the
first part of {name}`Catalog.supported_iff`. -/
theorem Catalog.Valid.namesUnique {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits) :
    catalog.NamesUnique :=
  ((Catalog.supported_iff limits catalog).mp valid).1

/-- For every valid catalog, position and table at the position, the table is supported under the
limits. Proof sketch: the object at the position is a catalog object, and a table object is supported
only when its table is. -/
theorem Catalog.Valid.tableSupported {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {position : Nat} {table : CatalogTable} (present : catalog.tableAt position = some table) :
    table.supported limits = true := by
  unfold Catalog.tableAt at present
  split at present <;> try contradiction
  rename_i object name atPosition
  cases present
  have supported := valid.object (List.mem_of_getElem? atPosition)
  simp only [CatalogObject.supported, Bool.and_eq_true] at supported
  exact supported.1

/-- For every catalog, extension and position of a table in the catalog, the catalog with the
extension appended has the same table at the position. Proof sketch: a position below the length
reads the same object in the longer list ({lit}`List.getElem?_append_left`). -/
theorem Catalog.tableAt_append_of_some {catalog : Catalog} (extension : Catalog) {position : Nat}
    {table : CatalogTable} (present : catalog.tableAt position = some table) :
    (catalog ++ extension).tableAt position = some table := by
  unfold Catalog.tableAt at present ⊢
  cases found : catalog[position]? with
  | none => simp [found] at present
  | some object =>
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_append_left bound, found]
    simpa [found] using present

/-- For every catalog, extension, name and table found by {name}`Catalog.findTable`, the catalog
with the extension appended finds the same table. Proof sketch: {name}`findPosition_append`. -/
theorem Catalog.findTable_append_of_some {catalog : Catalog} (extension : Catalog) {name : Identifier}
    {found : Nat × CatalogTable} (present : catalog.findTable name = some found) :
    (catalog ++ extension).findTable name = some found := by
  unfold Catalog.findTable Catalog.find at present ⊢
  cases hfind : findPosition (fun object => object.name.sameName name && !object.isTrigger) catalog with
  | none => simp [hfind] at present
  | some pair =>
    rw [findPosition_append extension hfind]
    simpa [hfind] using present

/-- For every limits, catalog, extension and object that is supported under the catalog, the
object is supported under the catalog with the extension appended. Proof sketch: a table or view does not read
the catalog, and the table of an index and of a trigger keeps its position and its name
({lit}`Catalog.tableAt_append_of_some`, {lit}`Catalog.findTable_append_of_some`). -/
theorem CatalogObject.supported_append {limits : Limits} {catalog : Catalog} {object : CatalogObject}
    (supported : object.supported limits catalog = true) (extension : Catalog) :
    object.supported limits (catalog ++ extension) = true := by
  unfold CatalogObject.supported at supported ⊢
  cases entry : object.entry with
  | table table => simpa only [entry] using supported
  | view _ => simpa only [entry] using supported
  | index index =>
    simp only [entry, Bool.and_eq_true] at supported ⊢
    refine ⟨supported.1, ?_⟩
    cases found : catalog.tableAt index.table with
    | none => simp [found] at supported
    | some table =>
      rw [Catalog.tableAt_append_of_some extension found]
      simpa [found] using supported.2
  | trigger trigger =>
    simp only [entry, Bool.and_eq_true] at supported ⊢
    refine ⟨supported.1, ?_⟩
    cases found : catalog.findTable trigger.table with
    | none => simp [found] at supported
    | some pair => simp [Catalog.findTable_append_of_some extension found]

/-- For every valid catalog and object: if the object is a trigger or has a name that the catalog
does not find, and it is supported under the catalog with the object appended, then the catalog
with the object appended is valid. This is the law of CREATE TABLE, CREATE VIEW, CREATE INDEX and CREATE TRIGGER. Proof sketch: the folded names stay unique ({name}`CatalogStep.namesUnique`), and every
old object stays supported ({name}`CatalogObject.supported_append`). -/
theorem Catalog.Valid.append {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    (object : CatalogObject) (fresh : object.isTrigger = false → catalog.find object.name = none)
    (supported : object.supported limits (catalog ++ [object]) = true) :
    (catalog ++ [object]).Valid limits := by
  refine (Catalog.supported_iff limits _).mpr ⟨?_, ?_⟩
  · cases kind : object.isTrigger
    · exact (CatalogStep.append object (fresh kind)).namesUnique valid.namesUnique
    · exact (CatalogStep.appendTrigger object kind).namesUnique valid.namesUnique
  · intro object' inside
    rcases List.mem_append.mp inside with old | new
    · exact CatalogObject.supported_append (valid.object old) [object]
    · rw [List.mem_singleton.mp new]
      exact supported

/-- Appending a view with a fresh, nonreserved name preserves catalog validity for
every unresolved body, including missing references and cycles. Proof sketch:
{name}`Catalog.Valid.append` checks the new name; view support reads no body. -/
theorem Catalog.Valid.createView {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    (name : Identifier) (view : CatalogView) (fresh : catalog.find name = none)
    (ordinary : reservedName name = false) : (catalog.createView name view).Valid limits := by
  exact valid.append {name, entry := .view view} (fun _ => fresh)
    (by simp [CatalogObject.supported, ordinary])

/-- A trigger with an ordinary name on a known table preserves validity.
The table remains present when the trigger is appended.
Proof sketch: Apply the catalog append rule. The existing target lookup still succeeds after the append. -/
theorem Catalog.Valid.appendTrigger {limits : Limits} {catalog : Catalog} {name : Identifier}
    {trigger : CatalogTrigger} (valid : catalog.Valid limits) (notReserved : reservedName name = false)
    (found : (catalog.findTable trigger.table).isSome = true) :
    (catalog.createTrigger name trigger).Valid limits := by
  refine valid.append _ (fun isTrigger => absurd isTrigger (by simp [CatalogObject.isTrigger,
    CatalogEntry.isTrigger])) ?_
  obtain ⟨pair, present⟩ := Option.isSome_iff_exists.mp found
  simp [CatalogObject.supported, notReserved, Catalog.findTable_append_of_some
    [{ name, entry := .trigger trigger }] present]

end Belay.Sqlite.Model
