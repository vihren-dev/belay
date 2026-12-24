module

public import Belay.Sqlite.Model.Catalog.ParentMapLaws
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.ContextLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges

public section

set_option doc.verso true

/-! The unique keys of the tables after ALTER TABLE DROP COLUMN (ADR 0019, D4): the keys of the table that
lost the column are the keys before, with the positions of their terms changed ({lit}`UniqueKey.dropColumn`),
and the keys of every other table are as they were. -/

namespace Belay.Sqlite.Model

/-- For every column and index: the column after the drop of another column has the collation that it had.
Proof sketch: the drop changes only the CHECK constraints, the generated expression and the foreign keys. -/
@[simp] theorem CatalogColumn.collation_dropColumn (index : Nat) (column : CatalogColumn) :
    (column.dropColumn index).collation = column.collation := by rfl

/-- For every columns, index, position other than the index and column map: the column at the image of the
position in the columns without the column at the index, mapped, is the column at the position, mapped. Proof
sketch: {lit}`List.getElem?_eraseIdx` and a case split on the position against the index. -/
theorem dropColumn_getElem? {α β : Type} (items : List α) (index position : Nat) (map : α → β)
    (other : position ≠ index) :
    ((items.eraseIdx index).map map)[dropPosition index position]? = items[position]?.map map := by
  by_cases before : position < index
  · simp [dropPosition_eq, before, List.getElem?_eraseIdx]
  · simp only [dropPosition_eq, before, ↓reduceIte, List.getElem?_map, List.getElem?_eraseIdx]
    simp only [show ¬(position - 1 < index) by omega, ↓reduceIte, Nat.sub_add_cancel (show 1 ≤ position by omega)]

/-- For every columns, index and positions that do not name the index: the key of the positions of the
columns without the column at the index, with the positions changed, is the key of the positions of the
columns with its terms changed ({name}`UniqueKey.dropColumn`). Proof sketch: each term reads the collation of
the column at its position, which {name}`dropColumn_getElem?` finds in both. -/
theorem UniqueKey.ofColumns_dropColumn (columns : List CatalogColumn) (index : Nat) (positions : List Nat)
    (other : ∀ position ∈ positions, position ≠ index) :
    UniqueKey.ofColumns ((columns.eraseIdx index).map (·.dropColumn index)) (positions.map (dropPosition index)) =
      (UniqueKey.ofColumns columns positions).dropColumn index := by
  simp only [UniqueKey.ofColumns_eq, UniqueKey.dropColumn, List.map_map, Option.map_none]
  congr 1
  apply List.map_congr_left
  intro position member
  simp only [Function.comp, KeyTerm.dropColumn, IndexKey.dropColumn]
  rw [dropColumn_getElem? columns index position (fun column => column.dropColumn index) (other position member)]
  cases columns[position]? <;> rfl

/-- For every list, indexed map, tests and function: if each mapped item gives what the item gives, mapped, the
filtered list of the mapped list is the filtered list, mapped. Proof sketch: induction over the list, with the
shifted map for the tail ({lit}`List.mapIdx_cons`). -/
theorem List.filterMap_mapIdx_eq_map {α β γ : Type} (items : List α) (move : Nat → α → α) (pick : α → Option β)
    (pickMoved : α → Option γ) (transform : β → γ)
    (same : ∀ slot item, pickMoved (move slot item) = (pick item).map transform) :
    (items.mapIdx move).filterMap pickMoved = (items.filterMap pick).map transform := by
  induction items generalizing move with
  | nil => simp
  | cons item rest ih =>
    have tail := ih (fun slot => move (slot + 1)) (fun slot other => same (slot + 1) other)
    rw [List.mapIdx_cons, List.filterMap_cons, List.filterMap_cons, same 0 item]
    cases pick item <;> simp [tail]

/-- For every table that can lose the column at the index: the keys of its primary key and UNIQUE constraints
after the drop are those before it with their positions changed. Proof sketch: the positions of the keys after
the drop are the positions before it, mapped; none of them names the column, so
{name}`UniqueKey.ofColumns_dropColumn` applies to each. -/
theorem CatalogTable.declaredKeys_dropColumnAt {table : CatalogTable} {index : Nat} (clean : table.DropsCleanly index) :
    ((if (table.dropColumnAt index).primaryKey.isEmpty then [] else [(table.dropColumnAt index).primaryKey]) ++
        (table.dropColumnAt index).uniqueKeys).map (UniqueKey.ofColumns (table.dropColumnAt index).columns) =
      (((if table.primaryKey.isEmpty then [] else [table.primaryKey]) ++ table.uniqueKeys).map
        (UniqueKey.ofColumns table.columns)).map (UniqueKey.dropColumn index) := by
  have positions : (if (table.dropColumnAt index).primaryKey.isEmpty then [] else [(table.dropColumnAt index).primaryKey]) ++
      (table.dropColumnAt index).uniqueKeys =
      ((if table.primaryKey.isEmpty then [] else [table.primaryKey]) ++ table.uniqueKeys).map (·.map (dropPosition index)) := by
    by_cases empty : table.primaryKey.isEmpty
    · simp [CatalogTable.dropColumnAt, empty]
    · simp [CatalogTable.dropColumnAt, empty]
  rw [positions, List.map_map, List.map_map]
  apply List.map_congr_left
  intro keyPositions member
  simp only [Function.comp]
  have other : ∀ p ∈ keyPositions, p ≠ index := by
    rcases List.mem_append.mp member with primary | keys
    · by_cases empty : table.primaryKey.isEmpty
      · simp [empty] at primary
      · simp only [empty, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at primary
        subst primary
        exact clean.primary
    · exact clean.keys keyPositions keys
  exact UniqueKey.ofColumns_dropColumn table.columns index keyPositions other

/-- For every catalog, position, index and table that can lose the column: the unique keys of the table after the
drop are the unique keys before it with their positions changed ({name}`UniqueKey.dropColumn`). Proof sketch: the
declared keys are mapped ({name}`CatalogTable.declaredKeys_dropColumnAt`), and the unique indexes on the table
are mapped one by one ({name}`List.filterMap_mapIdx_eq_map`). -/
theorem Catalog.uniqueKeys_dropColumn_same (catalog : Catalog) {position index : Nat} {table : CatalogTable}
    (clean : table.DropsCleanly index) :
    (catalog.dropColumn position index).uniqueKeys position (table.dropColumnAt index) =
      (catalog.uniqueKeys position table).map (UniqueKey.dropColumn index) := by
  simp only [Catalog.uniqueKeys_eq]
  unfold Catalog.dropColumn
  rw [CatalogTable.declaredKeys_dropColumnAt clean]
  conv => rhs; rw [List.map_append]
  congr 1
  apply List.filterMap_mapIdx_eq_map
  intro slot object
  rcases object with ⟨name, entry⟩
  cases entry with
  | table _ => by_cases at_position : slot = position <;> simp [CatalogObject.dropColumn, at_position]
  | index definition =>
    by_cases onTable : definition.table = position
    · simp [CatalogObject.dropColumn, onTable, CatalogIndex.dropColumn]
      split <;> simp [CatalogIndex.uniqueKey_eq, UniqueKey.dropColumn]
    · simp [CatalogObject.dropColumn, onTable, CatalogIndex.dropColumn]
  | view _ => simp [CatalogObject.dropColumn]
  | trigger _ => simp [CatalogObject.dropColumn]

/-- For every catalog, two different positions, index and table: the unique keys of the table at the other position
after the drop are those before it. Proof sketch: the declared keys come from the table, and an index of the table
at the other position is not changed ({name}`CatalogIndex.dropColumn`). -/
theorem Catalog.uniqueKeys_dropColumn_other (catalog : Catalog) {position other : Nat} (index : Nat)
    (table : CatalogTable) (different : other ≠ position) :
    (catalog.dropColumn position index).uniqueKeys other table = catalog.uniqueKeys other table := by
  simp only [Catalog.uniqueKeys_eq]
  unfold Catalog.dropColumn
  congr 1
  have := List.filterMap_mapIdx_eq_map catalog (CatalogObject.dropColumn position index)
    (fun object => match object.entry with
      | .index definition => if (definition.table == other && definition.unique) = true then some definition.uniqueKey else none
      | .table _ | .view _ | .trigger _ => none)
    (fun object => match object.entry with
      | .index definition => if (definition.table == other && definition.unique) = true then some definition.uniqueKey else none
      | .table _ | .view _ | .trigger _ => none) id ?_
  · rw [List.map_id] at this
    exact this
  · intro slot object
    rcases object with ⟨name, entry⟩
    cases entry with
    | table _ => by_cases at_position : slot = position <;> simp [CatalogObject.dropColumn, at_position]
    | index definition =>
      by_cases onTable : definition.table = position
      · simp [CatalogObject.dropColumn, CatalogIndex.dropColumn, onTable, Ne.symm different]
      · simp [CatalogObject.dropColumn, onTable, CatalogIndex.dropColumn]
    | view _ => simp [CatalogObject.dropColumn]
    | trigger _ => simp [CatalogObject.dropColumn]

/-- For every table and index, the new columns are the surviving columns in order
with references adjusted for the drop. Proof sketch: unfold {name}`CatalogTable.dropColumnAt`. -/
theorem CatalogTable.columns_dropColumnAt (table : CatalogTable) (index : Nat) :
    (table.dropColumnAt index).columns = (table.columns.eraseIdx index).map (·.dropColumn index) := by rfl

/-- At every index, a column term reads only its own position. An expression term
reads the columns of the expression. Proof sketch: inspect the term. -/
theorem KeyTerm.readsColumn_eq (index : Nat) (term : KeyTerm) :
    term.readsColumn index = match term with
      | .column position => position == index
      | .expression value => value.readsColumn index := by cases term <;> rfl

/-- At every index, a drop adjusts the position of a column term or all positions
in an expression term. Proof sketch: inspect the term. -/
theorem KeyTerm.dropColumn_eq (index : Nat) (term : KeyTerm) :
    term.dropColumn index = match term with
      | .column position => .column (dropPosition index position)
      | .expression value => .expression (value.dropColumn index) := by cases term <;> rfl

/-- For every index key and position, the drop adjusts only its term.
Proof sketch: unfold the key update. -/
theorem IndexKey.dropColumn_eq (index : Nat) (key : IndexKey) :
    key.dropColumn index = { key with term := key.term.dropColumn index } := by rfl

/-- A unique key reads a column if any term or its optional filter reads the column.
Proof sketch: unfold the search. -/
theorem UniqueKey.readsColumn_eq (index : Nat) (key : UniqueKey) :
    key.readsColumn index =
      (key.terms.any (·.term.readsColumn index) || (key.filter.map (·.readsColumn index)).getD false) := by rfl

/-- For every unique key and position, the drop adjusts all terms and the optional filter.
Proof sketch: unfold the key update. -/
theorem UniqueKey.dropColumn_eq (index : Nat) (key : UniqueKey) :
    key.dropColumn index =
      { terms := key.terms.map (·.dropColumn index), filter := key.filter.map (·.dropColumn index) } := by rfl

/-- For every catalog, position, index and table that can lose the column, when no index of the catalog reads it:
no unique key of the table reads the column. Proof sketch: a declared key names positions other than the index
({name}`CatalogTable.DropsCleanly`) and has no filter; the key of an index is read by no term or filter. -/
theorem Catalog.uniqueKeys_free {catalog : Catalog} {position index : Nat} {table : CatalogTable}
    (clean : table.DropsCleanly index)
    (indexes : ∀ object ∈ catalog, ∀ definition, object.entry = .index definition →
      definition.readsColumn position index = false) :
    ∀ key ∈ catalog.uniqueKeys position table, key.readsColumn index = false := by
  intro key member
  rw [Catalog.uniqueKeys_eq] at member
  rcases List.mem_append.mp member with declared | fromIndex
  · obtain ⟨keyPositions, inDeclared, rfl⟩ := List.mem_map.mp declared
    have other : ∀ p ∈ keyPositions, p ≠ index := by
      rcases List.mem_append.mp inDeclared with primary | keys
      · by_cases empty : table.primaryKey.isEmpty
        · simp [empty] at primary
        · simp only [empty, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at primary
          subst primary
          exact clean.primary
      · exact clean.keys keyPositions keys
    simp only [UniqueKey.readsColumn, UniqueKey.ofColumns_eq, List.any_map, Option.map_none, Option.getD_none, Bool.or_false,
      List.any_eq_false, Function.comp, KeyTerm.readsColumn]
    intro p member
    simpa using other p member
  · obtain ⟨object, inCatalog, picked⟩ := List.mem_filterMap.mp fromIndex
    rcases object with ⟨name, entry⟩
    cases entry with
    | index definition =>
      have free := indexes ⟨name, .index definition⟩ inCatalog definition rfl
      simp only at picked
      split at picked
      · rename_i onTable
        cases picked
        have table : definition.table = position := by simpa using (Bool.and_eq_true_iff.mp onTable).1
        simpa [UniqueKey.readsColumn, CatalogIndex.readsColumn, CatalogIndex.uniqueKey_eq, table] using free
      · simp at picked
    | table _ | view _ | trigger _ => simp at picked

/-! What a foreign key finds after ALTER TABLE DROP COLUMN (ADR 0019, D4): a foreign key that does not name
the table with the dropped column finds the same parent table, with the same parent key, as before. The drop
changes only the table at the position and the indexes of that table, and the lookup of a parent by the name
of another table reads neither. -/

/-- For every position, index, slot and object: the drop keeps the name of the object. Proof sketch: the drop
changes only the entry of a table at the dropped position and the entry of an index, and it leaves the name field
as it is. -/
@[simp] theorem CatalogObject.name_dropColumn (position index slot : Nat) (object : CatalogObject) :
    (object.dropColumn position index slot).name = object.name := by
  rcases object with ⟨name, entry⟩
  cases entry with
  | table _ => by_cases at_position : slot = position <;> simp [CatalogObject.dropColumn, at_position]
  | index _ | view _ | trigger _ => simp [CatalogObject.dropColumn]

/-- For every position, index, slot and object: the object after the drop is a trigger exactly when the object is
a trigger. The formula says nothing about the other kinds of object. Proof sketch: the drop changes only the entry
of a table or an index, and neither is a trigger. -/
@[simp] theorem CatalogObject.isTrigger_dropColumn (position index slot : Nat) (object : CatalogObject) :
    (object.dropColumn position index slot).isTrigger = object.isTrigger := by
  rcases object with ⟨name, entry⟩
  cases entry with
  | table _ =>
    by_cases at_position : slot = position <;>
      simp [CatalogObject.dropColumn, CatalogObject.isTrigger_eq, at_position]
  | index _ | view _ | trigger _ => simp [CatalogObject.dropColumn, CatalogObject.isTrigger_eq]

/-- For every catalog, position, index and name: the first table, view or index with the name in the catalog
after the drop is the one that is first before it, at the same place, with the drop applied. Proof sketch: the
instance of {name}`Catalog.find_mapIdx` for {name}`CatalogObject.dropColumn`, which keeps names and kinds. -/
theorem Catalog.find_dropColumn (catalog : Catalog) (position index : Nat) (name : Identifier) :
    (catalog.dropColumn position index).find name =
      (catalog.find name).map fun (slot, object) => (slot, object.dropColumn position index slot) :=
  Catalog.find_mapIdx catalog _ (fun _ _ => by simp) (fun _ _ => by simp) name

/-- For every catalog, two different positions, index, table and key: the indexes of the table at the other
position that a parent key can use are the same after the drop. Proof sketch: an object stays as it is unless it
is the table at the dropped position or an index of that table, and neither is an index of the other table. -/
theorem Catalog.parentIndexes_dropColumn_other (catalog : Catalog) {position other : Nat} (index : Nat)
    (table : CatalogTable) (different : other ≠ position) :
    (catalog.dropColumn position index).parentIndexes other table = catalog.parentIndexes other table := by
  have key := List.filterMap_mapIdx_eq_map catalog (CatalogObject.dropColumn position index)
    (fun object => match object.entry with
      | .index definition =>
        if definition.table != other || !definition.unique || definition.filter.isSome then none
        else (definition.keys.mapM fun (key : IndexKey) => match key.term with
          | .column column => some (column, key.collation)
          | .expression _ => none).map (false, ·)
      | .table _ | .view _ | .trigger _ => none)
    (fun object => match object.entry with
      | .index definition =>
        if definition.table != other || !definition.unique || definition.filter.isSome then none
        else (definition.keys.mapM fun (key : IndexKey) => match key.term with
          | .column column => some (column, key.collation)
          | .expression _ => none).map (false, ·)
      | .table _ | .view _ | .trigger _ => none) id ?_
  · rw [List.map_id] at key
    rw [Catalog.parentIndexes_eq, Catalog.parentIndexes_eq]
    unfold Catalog.dropColumn
    dsimp only
    congr 1
  · intro slot object
    rcases object with ⟨name, entry⟩
    cases entry with
    | table _ => by_cases at_position : slot = position <;> simp [CatalogObject.dropColumn, at_position]
    | index definition =>
      by_cases onTable : definition.table = position
      · simp [CatalogObject.dropColumn, CatalogIndex.dropColumn, onTable, Ne.symm different]
      · simp [CatalogObject.dropColumn, onTable, CatalogIndex.dropColumn]
    | view _ => simp [CatalogObject.dropColumn]
    | trigger _ => simp [CatalogObject.dropColumn]

/-- For every catalog, position, index, object at the position and foreign key: if the key does not name the
object by its table name, the parent that the key finds after the drop is the parent that it finds before it.
Proof sketch: the first object with the name of the key is at the same place after the drop
({name}`Catalog.find_dropColumn`) and is not at the dropped position, where the name does not fit; there it is
unchanged unless it is an index, which no parent lookup uses, and its parent indexes are the same
({name}`Catalog.parentIndexes_dropColumn_other`). -/
theorem Catalog.parentLink_dropColumn (catalog : Catalog) {position : Nat} (index : Nat) {object : CatalogObject}
    (at_position : catalog[position]? = some object) (key : ForeignKey)
    (other : key.table.sameName object.name = false) :
    (catalog.dropColumn position index).parentLink key = catalog.parentLink key := by
  have found := Catalog.find_dropColumn catalog position index key.table
  have keyed : ∀ slot, Catalog.parentKey (catalog.dropColumn position index) slot = Catalog.parentKey catalog slot ∨
      slot = position := by
    intro slot
    by_cases same : slot = position
    · exact Or.inr same
    · refine Or.inl ?_
      funext parent key
      exact Catalog.parentKey_of_indexes (Catalog.parentIndexes_dropColumn_other catalog index parent same) key
  rw [Catalog.parentLink_eq, Catalog.parentLink_eq]
  rcases hold : catalog.find key.table with _ | ⟨slot, found_object⟩
  · simp [found, hold]
  · have spec := Catalog.find_named hold
    have different : slot ≠ position := by
      intro same
      subst same
      rw [at_position] at spec
      obtain ⟨same_object, named⟩ := spec
      cases Option.some.inj same_object
      simp [named] at other
    rcases found_object with ⟨name, entry⟩
    cases entry with
    | table parent =>
      rw [found, hold]
      simp only [Option.map_some, CatalogObject.dropColumn, different, ↓reduceIte]
      rcases keyed slot with same | same
      · rw [same]
      · exact absurd same different
    | index _ => simp [found, hold, CatalogObject.dropColumn]
    | view _ => simp [found, hold, CatalogObject.dropColumn]
    | trigger _ => simp [found, hold, CatalogObject.dropColumn]

/-! The foreign keys of a table after ALTER TABLE DROP COLUMN (ADR 0019, D4): every foreign key that stays is a
foreign key of the table before the drop, with the positions of its child columns changed, and it did not name the
dropped column. -/

/-- For every table that can lose the column at the index and every foreign key of the table without the column:
the table had a foreign key that did not name the column, and the foreign key is that one with the positions of its
child columns changed. Proof sketch: a key of a column that stays is a key of that column with its positions
changed, and so is a key of the table constraints; {name}`CatalogTable.DropsCleanly` says that none names the
column. -/
theorem CatalogTable.mem_allForeignKeys_dropColumnAt {table : CatalogTable} {index : Nat}
    (clean : table.DropsCleanly index) {key' : ForeignKey} (member : key' ∈ (table.dropColumnAt index).allForeignKeys) :
    ∃ key ∈ table.allForeignKeys, index ∉ key.columns ∧ key' = key.mapColumns (dropPosition index) := by
  rw [CatalogTable.allForeignKeys_eq] at member ⊢
  simp only [CatalogTable.dropColumnAt, List.mem_append, List.mem_flatMap, List.mem_map] at member
  rcases member with ⟨column', ⟨column, inColumns, rfl⟩, inKeys⟩ | ⟨key, inTable, rfl⟩
  · simp only [CatalogColumn.dropColumn, List.mem_map] at inKeys
    obtain ⟨key, inColumn, rfl⟩ := inKeys
    exact ⟨key, List.mem_append_left _ (List.mem_flatMap.mpr ⟨column, List.mem_of_mem_eraseIdx inColumns, inColumn⟩),
      clean.foreign column inColumns key inColumn, by rw [ForeignKey.mapColumns_eq]; rfl⟩
  · exact ⟨key, List.mem_append_right _ inTable, clean.tableForeign key inTable, by rw [ForeignKey.mapColumns_eq]; rfl⟩

/-- For every admitted drop and declared key, the parent avoids the removed cell and the new
selection moves only its surviving positions. Proof sketch: use the comparison for incoming
references and {name}`Catalog.parentLink_dropColumn` for all other names. -/
theorem Catalog.droppable_foreign {catalog : Catalog} {position index : Nat} (ok : catalog.droppable position index = true)
    {object : CatalogObject} (at_position : catalog[position]? = some object) {slot : Nat} {table : CatalogTable}
    (found : catalog.tableAt slot = some table) {key : ForeignKey} (member : key ∈ table.allForeignKeys) :
    (catalog.parentLink key).avoidsColumn position index = true ∧
    (catalog.dropColumn position index).parentLink key = (catalog.parentLink key).dropColumn position index := by
  by_cases awayName : key.table.sameName object.name = false
  · rw [Catalog.parentLink_dropColumn catalog index at_position key awayName]
    cases link : catalog.parentLink key with
    | located slot parent =>
      have away := Catalog.parentLink_position_ne at_position key awayName (Or.inl ⟨_, link⟩)
      cases parent <;> simp [ParentLink.avoidsColumn, ParentLink.dropColumn, away]
    | missing | mismatch _ => simp [ParentLink.avoidsColumn, ParentLink.dropColumn]
  unfold Catalog.droppable at ok
  rw [at_position] at ok
  rcases object with ⟨name, entry⟩
  cases entry with
  | table dropped =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨other, inList⟩ : ∃ other, ({ name := other, entry := .table table } : CatalogObject) ∈ catalog := by
      rw [Catalog.tableAt_eq] at found
      rcases hold : catalog[slot]? with _ | ⟨n, e⟩
      · simp [hold] at found
      · cases e <;> simp_all
        exact ⟨n, List.mem_of_getElem? hold⟩
    have allowed := List.all_eq_true.mp ok.2 _ inList
    simp only [CatalogObject.allowsDrop] at allowed
    have named : key.table.sameName name = true := by simpa using awayName
    simpa [named] using List.all_eq_true.mp allowed key member
  | index _ | view _ | trigger _ => simp at ok

/-- For every parent key, only the parent half of each pair moves. Proof sketch: split by key. -/
theorem ParentKey.dropColumn_eq (key : ParentKey) (index : Nat) :
    key.dropColumn index = match key with
    | .rowid => .rowid
    | .columns pairs => .columns (pairs.map fun p => (p.1, dropPosition index p.2)) := by
  cases key <;> rfl

/-- Each selection moves only if it points to the altered table. Proof sketch: split by selection. -/
theorem ParentLink.dropColumn_eq (link : ParentLink) (position index : Nat) :
    link.dropColumn position index = match link with
    | .located slot parent => .located slot (if slot = position then parent.dropColumn index else parent)
    | .missing => .missing
    | .mismatch slot => .mismatch slot := by
  cases link <;> rfl

/-- A selected index avoids the removed column exactly when every pair does.
Proof sketch: unfold the check at the altered position. -/
theorem ParentLink.avoidsColumn_eq (position index : Nat) (pairs : List (Nat × Nat)) :
    (ParentLink.located position (.columns pairs)).avoidsColumn position index =
      pairs.all (·.2 != index) := by simp [ParentLink.avoidsColumn]

end Belay.Sqlite.Model
