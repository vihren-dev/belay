module

public import Belay.Sqlite.Model.Catalog.AddColumnLookupLaws
public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
public import Belay.Sqlite.Model.Catalog.ParentMapLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Catalog.AddColumnLookupLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import all Belay.Sqlite.Model.Catalog.DatabaseData
import all Belay.Sqlite.Model.Catalog.ParentMapLaws
import all Belay.Sqlite.Model.Catalog.ParentSchemaLaws

public section

set_option doc.verso true

/-! The columns that a selected parent key reads. They are columns of the child declaration and
of the parent table, which lets ADD COLUMN premises about a mapping follow from facts about the
declarations and the parent indexes. -/

namespace Belay.Sqlite.Model

/-- For every parent table, foreign key, index and pairs: if {name}`matchIndex` gives the pairs,
each pair has a child column of the key and a parent column of the table. Proof sketch: each pair
comes from one index column, which names a column of the parent and a place of the key. -/
theorem matchIndex_pairs (parent : CatalogTable) (key : ForeignKey) (index : List (Nat × Collation))
    (pairs : List (Nat × Nat)) (matched : matchIndex parent key index = some pairs) :
    ∀ pair ∈ pairs, pair.2 < parent.columns.length ∧ pair.1 ∈ key.columns := by
  intro pair member
  unfold matchIndex at matched
  split at matched
  · cases matched
  · obtain ⟨⟨column, collation⟩, _, eq⟩ := mapM_option_mem _ index pairs matched pair member
    cases definition : parent.columns[column]? with
    | none => simp [definition] at eq
    | some found =>
      simp only [definition] at eq
      simp at eq
      obtain ⟨_, eq⟩ := eq
      cases place : key.referenced.findIdx? (·.sameName found.name) with
      | none => simp [place] at eq
      | some index' =>
        cases child : key.columns[index']? with
        | none => simp [place, child] at eq
        | some value =>
          simp [place, child] at eq
          subst eq
          exact ⟨(List.getElem?_eq_some_iff.mp definition).1, List.mem_of_getElem? child⟩

/-- For every catalog, position, parent table, foreign key and pairs: if the parent key is the
columns key with the pairs, each pair has a child column of the declaration; and if the parent
selection reads only columns below the width ({name}`CatalogTable.SelectionBelow`), each pair has a
parent column below the width. Proof sketch: an implicit key zips the child columns with the positions of
a parent index, and an explicit key takes its pairs from {name}`matchIndex_pairs`. -/
theorem Catalog.parentKey_pairs (catalog : Catalog) (position : Nat) (shape : CatalogTable) (key : ForeignKey)
    (pairs : List (Nat × Nat)) (selected : catalog.parentKey position shape key = some (.columns pairs)) :
    ∀ pair ∈ pairs, pair.1 ∈ key.columns ∧ (shape.SelectionBelow catalog position → pair.2 < shape.columns.length) := by
  intro pair member
  unfold Catalog.parentKey at selected
  have rest : ∀ named : Bool, (if (key.columns.length == 1 && named) = true then some ParentKey.rowid else
      if key.referenced.isEmpty = true then
        (List.find? (fun x => x.fst) (catalog.parentIndexes position shape)).bind fun x =>
          if (x.snd.length == key.columns.length) = true then
            some (ParentKey.columns (key.columns.zip (List.map (fun x => x.fst) x.snd)))
          else none
      else Option.map ParentKey.columns
        (List.findSome? (fun x => matchIndex shape key x.snd) (catalog.parentIndexes position shape))) =
      some (ParentKey.columns pairs) →
        pair.1 ∈ key.columns ∧ (shape.SelectionBelow catalog position → pair.2 < shape.columns.length) := by
    intro named chosen
    split at chosen
    · cases chosen
    · split at chosen
      · obtain ⟨⟨flag, index⟩, found, built⟩ := Option.bind_eq_some_iff.mp chosen
        split at built
        · cases built
          have parts := List.of_mem_zip member
          obtain ⟨entry, inIndex, eq⟩ := List.mem_map.mp parts.2
          exact ⟨parts.1, fun below => eq ▸ below.2 _ (List.mem_of_find?_eq_some found) entry inIndex⟩
        · cases built
      · obtain ⟨index, found, built⟩ := Option.map_eq_some_iff.mp chosen
        cases built
        obtain ⟨⟨_, entry⟩, inIndexes, matched⟩ := List.exists_of_findSome?_eq_some found
        have fits := matchIndex_pairs shape key entry pairs matched pair member
        exact ⟨fits.2, fun _ => fits.1⟩
  cases found : shape.rowidAlias with
  | none => exact rest false (by simpa [found] using selected)
  | some alias =>
    cases referenced : key.referenced with
    | nil => exact rest true (by simpa [found, referenced] using selected)
    | cons name more =>
      cases more with
      | nil => exact rest _ (by simpa [found, referenced] using selected)
      | cons other more => exact rest false (by simpa [found, referenced] using selected)

/-! The premises of ADD COLUMN on the columns that a mapping reads in the extended table, and the
selected mapping that meets them from facts about the declarations and the parent indexes. -/


/-- For every located catalog-selected parent link, its declared table was found at
that position and selected that parent key. Proof sketch: unpack the two successful
lookups in {name}`Catalog.parentLink`. -/
theorem Catalog.parentLink_located {catalog : Catalog} {foreign : ForeignKey} {position : Nat} {key : ParentKey}
    (selected : catalog.parentLink foreign = .located position key) :
    ∃ parent, catalog.findTable foreign.table = some (position, parent) ∧ catalog.parentKey position parent foreign = some key := by
  unfold Catalog.parentLink at selected
  split at selected
  · split at selected <;> cases selected
  · rename_i target parent found
    split at selected
    · rename_i comparison chosen
      cases selected
      exact ⟨parent, found, chosen⟩
    · cases selected

/-- The condition of ADD COLUMN on the declarations: if the target holds a table, every column of a
declaration of the table is a column of it. Without it a declaration that read a missing cell as
NULL reads the new cell. A target without a table requires nothing. The resolver builds declarations
from column names of the table, but the catalog type does not state this. -/
def Database.DeclarationsBelowAt (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table → ∀ key ∈ table.shape.allForeignKeys,
    ∀ place ∈ key.columns, place < table.shape.columns.length

/-- The condition of ADD COLUMN on parent selection: if the catalog has a table at the target, it
selects its parents below its width ({name}`CatalogTable.SelectionBelow`). A target without a table
requires nothing. -/
def Database.SelectionBelowAt (database : Database) (target : Nat) : Prop :=
  ∀ shape, database.catalog.tableAt target = some shape → shape.SelectionBelow database.catalog target

/-- The dependencies of a supplied mapping on the table at the target, which ADD COLUMN extends:
* its rows are wide ({name}`Table.RowsWide`), so the new cell is the one after the last column;
* each child column that a declaration of the table reads ({name}`ForeignKeyLink.childReads`) is a
  column of the table;
* each parent key that a mapping finds in the table reads only columns of the table
  ({name}`ParentKey.ReadsBelow`).
Without the first the new cell lands in the cell of an old column. Without the second a declaration
that read a missing cell as NULL reads the new cell. Without the third a parent key that named a
missing column names the new one. -/
structure Database.AddColumnReads (database : Database) (mapping : ForeignKeyMapping) (target : Nat)
    (table : Table) : Prop where
  /-- Each row of the table has one cell for each column. -/
  wide : table.RowsWide
  /-- Each child column that a declaration of the table reads is a column of the table. -/
  children : ∀ key ∈ table.shape.allForeignKeys, ∀ position ∈ (mapping.link target key).childReads,
    position < table.shape.columns.length
  /-- Each parent key that the mapping finds in the table reads only columns of the table. -/
  parents : ∀ other otherTable, database.table other = some otherTable →
    ∀ key ∈ otherTable.shape.allForeignKeys, ∀ comparison, mapping.parent other key = .located target comparison →
      comparison.ReadsBelow table.shape.columns.length

/-- For every database with a table at the target: if the rows of the table are wide, every column
of a declaration of the table is a column of it, and the table selects its parents below its width
({name}`CatalogTable.SelectionBelow`), the table meets {name}`Database.AddColumnReads` under the
mapping that the catalog selects. Proof sketch: a link reads only declaration columns, because
each pair of a selected key has a child column of the declaration ({name}`Catalog.parentKey_pairs`);
a parent key located at the target reads only columns below its width by the same lemma. -/
theorem Database.AddColumnReads.of_selected (database : Database) {target : Nat} {table : Table}
    (found : database.table target = some table) (wide : table.RowsWide)
    (declared : ∀ key ∈ table.shape.allForeignKeys, ∀ place ∈ key.columns, place < table.shape.columns.length)
    (below : table.shape.SelectionBelow database.catalog target) :
    database.AddColumnReads database.catalog.foreignKeyMapping target table := by
  have shape := Database.tableAt_of_table found
  refine ⟨wide, ?_, ?_⟩
  · intro key inside position reads
    have columns := declared key inside
    simp only [ForeignKeyMapping.link, Catalog.foreignKeyMapping, ForeignKeyLink.childReads] at reads
    cases link : database.catalog.parentLink key with
    | missing => rw [link] at reads; exact columns position reads
    | mismatch _ => rw [link] at reads; exact columns position reads
    | located place comparison =>
      rw [link] at reads
      obtain ⟨parent, _, chosen⟩ := Catalog.parentLink_located link
      cases comparison with
      | rowid => exact columns position (List.mem_of_mem_take reads)
      | columns pairs =>
        obtain ⟨pair, inPairs, eq⟩ := List.mem_map.mp reads
        exact eq ▸ columns _ (Catalog.parentKey_pairs _ _ _ key pairs chosen pair inPairs).1
  · intro other otherTable otherFound key declaredKey comparison selected
    cases comparison with
    | rowid => trivial
    | columns pairs =>
      intro pair inPairs
      obtain ⟨parent, search, chosen⟩ := Catalog.parentLink_located (catalog := database.catalog) selected
      obtain ⟨object, atPlace, entry, _⟩ := Catalog.findTable_some database.catalog _ _ _ search
      have present : database.catalog.tableAt target = some parent := by
        obtain ⟨_, objectEntry⟩ := object
        cases entry
        simp [Catalog.tableAt, atPlace]
      rw [shape, Option.some.injEq] at present
      subst present
      exact (Catalog.parentKey_pairs _ _ _ key pairs chosen pair inPairs).2 below

/-- The target condition applies to every matching table. Proof sketch: unfold the predicate. -/
theorem Database.SelectionBelowAt_iff (database : Database) (target : Nat) :
    database.SelectionBelowAt target ↔
    ∀ shape, database.catalog.tableAt target = some shape → shape.SelectionBelow database.catalog target := by rfl

/-- The target condition applies to every matching table. Proof sketch: unfold the predicate. -/
theorem Database.DeclarationsBelowAt_iff (database : Database) (target : Nat) :
    database.DeclarationsBelowAt target ↔
    ∀ table, database.table target = some table → ∀ key ∈ table.shape.allForeignKeys,
    ∀ place ∈ key.columns, place < table.shape.columns.length := by rfl

/-! What a valid catalog gives to ADD COLUMN on the selection of a parent key. -/


/-- For every valid catalog, position and table at the position: the table selects its parents below
its width ({name}`CatalogTable.SelectionBelow`). Proof sketch: the rowid alias, the primary key and
the UNIQUE constraints of a supported table name columns of the table, and an index of a valid catalog
is supported for the width of its table, so each parent index names columns below the width. -/
theorem Catalog.Valid.selectionBelow {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {position : Nat} {shape : CatalogTable} (present : catalog.tableAt position = some shape) :
    shape.SelectionBelow catalog position := by
  obtain ⟨_, _, _, _, primary, unique, alias, _⟩ := (CatalogTable.supported_iff _ _).mp (valid.tableSupported present)
  refine ⟨fun place found => ?_, ?_⟩
  · obtain ⟨_, _, column, atPlace, _⟩ := alias place found
    exact (List.getElem?_eq_some_iff.mp atPlace).1
  · intro entry member pair inside
    unfold Catalog.parentIndexes at member
    simp only [List.mem_append] at member
    rcases member with (primaryEntry | uniqueEntry) | indexEntry
    · split at primaryEntry
      · simp at primaryEntry
      · rw [List.mem_singleton] at primaryEntry
        subst primaryEntry
        obtain ⟨place, inKey, rfl⟩ := List.mem_map.mp inside
        exact primary place inKey
    · obtain ⟨key, inKeys, rfl⟩ := List.mem_map.mp uniqueEntry
      obtain ⟨place, inKey, rfl⟩ := List.mem_map.mp inside
      exact (unique key inKeys).2 place inKey
    · obtain ⟨object, inObject, kept⟩ := List.mem_filterMap.mp indexEntry
      have supported := valid.object inObject
      cases entry' : object.entry with
      | table _ => simp [entry'] at kept
      | view _ => simp [entry'] at kept
      | trigger _ => simp [entry'] at kept
      | index found =>
        simp only [entry'] at kept
        split at kept
        · cases kept
        · rename_i same
          obtain ⟨pairs, mapped, eq⟩ := Option.map_eq_some_iff.mp kept
          cases eq
          obtain ⟨indexKey, inKeys, built⟩ := mapM_option_mem _ found.keys pairs mapped pair inside
          simp only [CatalogObject.supported, entry', Bool.and_eq_true] at supported
          have table : found.table = position := Classical.byContradiction fun h => same (by simp [h])
          rw [table, present] at supported
          have bound : found.supported shape.columns.length = true := by simpa using supported.2
          simp only [CatalogIndex.supported, Bool.and_eq_true, List.all_eq_true, List.mem_filterMap,
            decide_eq_true_eq, forall_exists_index, and_imp] at bound
          obtain ⟨⟨⟨_, positions⟩, _⟩, _⟩ := bound
          cases term : indexKey.term with
          | expression _ => simp [term] at built
          | column place =>
            simp only [term, Option.some.injEq] at built
            subst built
            exact positions place indexKey inKeys (by rw [term])

/-- For every admitted database and target, the database meets {name}`Database.SelectionBelowAt`: if
the catalog has a table at the target, the table selects its parents below its width. A target
without a table requires nothing. Proof sketch: {name}`Catalog.Valid.selectionBelow` for the valid
catalog of an admitted database. -/
theorem Database.selectionBelowAt_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (target : Nat) : database.SelectionBelowAt target :=
  fun _ present => admitted.catalogSupported.selectionBelow present

/-! Selection of foreign key parents after CREATE, DROP and ADD COLUMN. -/


/-- The extra catalog entries of CREATE. Only the first AUTOINCREMENT table adds
an object after the one requested by the user. -/
def Catalog.createExtra (catalog : Catalog) (object : CatalogObject) : Catalog :=
  match object.entry with
  | .table shape => if (catalog ++ [object]).needsSequence shape then
      [{ name := Catalog.sequenceName, entry := .table Catalog.sequenceTable }] else []
  | .index _ | .view _ | .trigger _ => []

/-- CREATE adds the sequence table exactly when its user table needs it.
All other objects add nothing extra. Proof sketch: unfold the extra entries. -/
theorem Catalog.createExtra_eq (catalog : Catalog) (object : CatalogObject) :
    catalog.createExtra object = match object.entry with
      | .table shape => if (catalog ++ [object]).needsSequence shape then
          [{ name := Catalog.sequenceName, entry := .table Catalog.sequenceTable }] else []
      | .index _ | .view _ | .trigger _ => [] := by rfl

/-- The sequence table has no foreign keys. Proof sketch: inspect its two columns. -/
theorem Catalog.sequenceTable_noKeys : Catalog.sequenceTable.allForeignKeys = [] := by rfl

/-- For every catalog, key and extension, if the key already has a located parent,
it keeps that parent after the append. Proof sketch: apply the lookup law in the
located case. The other cases contradict the assumption. -/
theorem Catalog.parentLink_append_of_isLocated {catalog : Catalog} (extension : Catalog)
    {key : ForeignKey} (found : (catalog.parentLink key).isLocated = true) :
    (catalog ++ extension).parentLink key = catalog.parentLink key := by
  cases choice : catalog.parentLink key with
  | missing | mismatch => simp [choice, ParentLink.isLocated] at found
  | located parent comparison => exact Catalog.parentLink_append_of_located extension choice

/-- For every catalog and object: every declaration of every table of the catalog selects the same
parent link in the catalog with the object and any implicit sequence table appended. An
index or a table can change the selected parent of an old declaration. A view can too: it takes the
name of a parent that did not exist, and the link changes from missing to mismatch
({name}`Catalog.parentLink`). A trigger cannot. -/
def Catalog.CreateKeepsSelection (catalog : Catalog) (object : CatalogObject) : Prop :=
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog ++ [object] ++ catalog.createExtra object).parentLink key = catalog.parentLink key

/-- For every catalog and object: if the object is a table, every declaration of the table has
a located parent in the catalog with the object appended. Another object requires nothing. A
forward reference to a table that does not exist yet does not meet it. -/
def Catalog.CreateLocatesNewKeys (catalog : Catalog) (object : CatalogObject) : Prop :=
  ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
    ((catalog ++ [object]).parentLink key).isLocated = true

/-- For every catalog and positions to drop: every declaration of every kept table selects, after
the drop, the parent link that it selected before, moved to the kept positions. A removed index
that supported a parent key, or a removed parent, does not meet it. -/
def Catalog.DropKeepsSelection (catalog : Catalog) (positions : List Nat) : Prop :=
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys,
      (catalog.drop positions).parentLink key = (catalog.parentLink key).transport (keptBelow positions)

/-- For every catalog and positions to drop: every located parent of every declaration of every kept
table is kept. -/
def Catalog.DropKeepsParents (catalog : Catalog) (positions : List Nat) : Prop :=
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys, ∀ parent comparison,
      catalog.parentLink key = .located parent comparison → !positions.contains parent

/-- For every catalog, target and column: every declaration of every table of the catalog selects
the same parent link in the catalog with the column added to the target. -/
def Catalog.AddColumnKeepsSelection (catalog : Catalog) (target : Nat) (column : CatalogColumn) : Prop :=
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog.addColumn target column).parentLink key = catalog.parentLink key

/-- For every catalog, target and column: every declaration of the column has a located parent in
the catalog with the column added. A column without {lit}`REFERENCES` meets it. -/
def Catalog.AddColumnLocatesNewKeys (catalog : Catalog) (target : Nat) (column : CatalogColumn) : Prop :=
  ∀ key ∈ column.foreignKeys, ((catalog.addColumn target column).parentLink key).isLocated = true

/-- For every database and mapping: if the parent schemas of the database are compatible with the
mapping, they are compatible with the mapping that the catalog selects. Proof sketch: compatibility
makes the mapping equal to the selected parent link, which the selected mapping also reads. -/
theorem Database.ParentSchemasCompatible.selected {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) :
    database.ParentSchemasCompatible database.catalog.foreignKeyMapping := by
  intro position table present key declared
  obtain ⟨located, same⟩ := holds position table present key declared
  refine ⟨?_, rfl⟩
  change (database.catalog.parentLink key).isLocated = true
  rw [← same]
  exact located

/-- For every database with compatible parent schemas under a supplied mapping, and every object:
the catalog keeps the selected parent of every old declaration when CREATE appends the object
({name}`Catalog.CreateKeepsSelection`). So a statement for both atoms needs no premise for the
selection of old declarations. Proof sketch: {name}`Database.ParentSchemasCompatible.selection_append`
for the table at each position. -/
theorem Database.ParentSchemasCompatible.createKeepsSelection {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) (object : CatalogObject) :
    database.catalog.CreateKeepsSelection object :=
  fun position shape found key declared =>
    by
      rw [List.append_assoc]
      exact holds.selection_append _ position { shape, rows := database.rows.getD position [] }
        (by simp only [Database.table, found, Option.map_some]) key declared

/-- Old foreign keys keep their parents when the lookup reads only the original columns.
Proof sketch: Apply the parent lookup law for adding a column to each selected key. -/
theorem Catalog.AddColumnKeepsSelection.of_below {database : Database} {target : Nat}
    (column : CatalogColumn) (below : database.SelectionBelowAt target) :
    database.catalog.AddColumnKeepsSelection target column :=
  fun _ _ _ key _ => Catalog.parentLink_addColumn database.catalog target column key below

/-- For every catalog, view and foreign key whose referenced table name is not the name of the view:
the catalog with the view appended gives the key the parent link that the catalog gives. Proof
sketch: the name lookup skips the appended view ({name}`findPosition_append_single_rejected`), and a view
adds no index to the parent keys. -/
theorem Catalog.parentLink_createView_of_other_name (catalog : Catalog) (name : Identifier) (view : CatalogView)
    (key : ForeignKey) (other : name.sameName key.table = false) :
    (catalog.createView name view).parentLink key = catalog.parentLink key := by
  have lookup : (catalog.createView name view).find key.table = catalog.find key.table := by
    unfold Catalog.find Catalog.createView
    exact findPosition_append_single_rejected catalog (by simp [other])
  have tables : (catalog.createView name view).findTable key.table = catalog.findTable key.table := by
    unfold Catalog.findTable
    rw [lookup]
  have views : (catalog.createView name view).findView key.table = catalog.findView key.table := by
    unfold Catalog.findView
    rw [lookup]
  have indexes (position : Nat) (shape : CatalogTable) :
      (catalog.createView name view).parentKey position shape key = catalog.parentKey position shape key := by
    simp [Catalog.parentKey, Catalog.parentIndexes, Catalog.createView, List.filterMap_append]
  unfold Catalog.parentLink
  rw [tables, views]
  cases catalog.findTable key.table with
  | none => rfl
  | some pair => simp only [indexes]

/-- For every catalog and view: CREATE VIEW keeps the selected parent of every old declaration
when no declaration of a table names the view. Proof sketch: apply
{name}`Catalog.parentLink_createView_of_other_name` to each declaration. -/
theorem Catalog.createKeepsSelection_view (catalog : Catalog) (name : Identifier) (view : CatalogView)
    (unnamed : ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
      name.sameName key.table = false) :
    catalog.CreateKeepsSelection {name, entry := .view view} := fun position shape found key declared =>
  by simpa only [Catalog.createExtra, Catalog.createView, List.append_nil] using
    Catalog.parentLink_createView_of_other_name catalog name view key (unnamed position shape found key declared)

/-- CREATE preserves the selected parent of each existing declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.CreateKeepsSelection_iff (catalog : Catalog) (object : CatalogObject) :
    catalog.CreateKeepsSelection object ↔
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog ++ [object] ++ catalog.createExtra object).parentLink key = catalog.parentLink key := Iff.rfl

/-- CREATE locates every parent declared by the new table.
Proof sketch: unfold the selection condition. -/
theorem Catalog.CreateLocatesNewKeys_iff (catalog : Catalog) (object : CatalogObject) :
    catalog.CreateLocatesNewKeys object ↔
  ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
    ((catalog ++ [object]).parentLink key).isLocated = true := Iff.rfl

/-- DROP transports the selected parent of each surviving declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.DropKeepsSelection_iff (catalog : Catalog) (positions : List Nat) :
    catalog.DropKeepsSelection positions ↔
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys,
      (catalog.drop positions).parentLink key = (catalog.parentLink key).transport (keptBelow positions) := Iff.rfl

/-- DROP retains each located parent of a surviving declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.DropKeepsParents_iff (catalog : Catalog) (positions : List Nat) :
    catalog.DropKeepsParents positions ↔
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys, ∀ parent comparison,
      catalog.parentLink key = .located parent comparison → !positions.contains parent := Iff.rfl

/-- Adding a column preserves each existing parent selection.
Proof sketch: unfold the selection condition. -/
theorem Catalog.AddColumnKeepsSelection_iff (catalog : Catalog) (target : Nat) (column : CatalogColumn) :
    catalog.AddColumnKeepsSelection target column ↔
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog.addColumn target column).parentLink key = catalog.parentLink key := Iff.rfl

/-- Adding a column locates the parent of each new declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.AddColumnLocatesNewKeys_iff (catalog : Catalog) (target : Nat) (column : CatalogColumn) :
    catalog.AddColumnLocatesNewKeys target column ↔
  ∀ key ∈ column.foreignKeys, ((catalog.addColumn target column).parentLink key).isLocated = true := Iff.rfl

end Belay.Sqlite.Model
