module

public import Belay.Sqlite.Model.Catalog.DatabaseData
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! The parent key of a foreign key whose child columns move (ADR 0019, D4). When a column of the child
table is dropped, the child columns of its foreign keys get new positions, and a parent key of columns holds the
child position of each pair. The parent that a key finds does not depend on those positions, so the key of the
moved child columns finds the same parent table and the same parent columns, with moved child positions. -/

namespace Belay.Sqlite.Model

/-- The parent key with each child position changed by the function. The parent columns and the rowid key stay. -/
def ParentKey.mapChildren (move : Nat → Nat) : ParentKey → ParentKey
  | .rowid => .rowid
  | .columns pairs => .columns (pairs.map fun (child, parent) => (move child, parent))

/-- The parent link with the child positions of its parent key changed by the function. -/
def ParentLink.mapChildren (move : Nat → Nat) : ParentLink → ParentLink
  | .located position key => .located position (key.mapChildren move)
  | .mismatch position => .mismatch position
  | .missing => .missing

/-- The foreign key with its child columns changed by the function. -/
def ForeignKey.mapColumns (move : Nat → Nat) (key : ForeignKey) : ForeignKey :=
  { key with columns := key.columns.map move }

/-- For every function, optional results and list: mapping the results of an optional function and collecting
them is collecting them and mapping the list. Proof sketch: induction over the list. -/
theorem List.mapM_option_map {α β γ : Type} (step : α → Option β) (change : β → γ) (items : List α) :
    items.mapM (fun item => (step item).map change) = (items.mapM step).map (List.map change) := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    cases hold : step item with
    | none => simp [List.mapM_cons, hold]
    | some value =>
      simp only [List.mapM_cons, hold, Option.map_some, ih]
      cases List.mapM step rest <;> simp

/-- For every optional place, lookup of a child by place, function and parent column: pairing the moved child with
the column is moving the child of the pair. Proof sketch: a case split on the place and on the lookup. -/
theorem option_bind_map_pair (found : Option Nat) (look : Nat → Option Nat) (move : Nat → Nat) (column : Nat) :
    (found.bind fun place => (Option.map move (look place)).bind fun child => some (child, column)) =
      found.bind ((Option.map fun pair => (move pair.fst, pair.snd)) ∘
        fun place => (look place).bind fun child => some (child, column)) := by
  cases found with
  | none => rfl
  | some place => cases hold : look place <;> simp [hold]

/-- For every parent table, key, function and index: the pairs of an index that the key of the moved child
columns names are the pairs that the key names, with the child positions moved. Proof sketch: the child of a pair
is the column of the key at the place of the referenced name, and the columns of the moved key are the columns
mapped, so each step of the collection maps its result ({name}`List.mapM_option_map`). -/
theorem matchIndex_mapColumns (parent : CatalogTable) (key : ForeignKey) (move : Nat → Nat)
    (index : List (Nat × Collation)) :
    matchIndex parent (key.mapColumns move) index =
      (matchIndex parent key index).map (List.map fun (child, column) => (move child, column)) := by
  unfold matchIndex
  simp only [ForeignKey.mapColumns, List.length_map]
  by_cases lengths : (index.length != key.columns.length) = true
  · simp [lengths]
  · simp only [lengths, Bool.false_eq_true, ↓reduceIte]
    rw [← List.mapM_option_map]
    congr 1
    funext entry
    obtain ⟨column, collation⟩ := entry
    cases parent.columns[column]? with
    | none => simp
    | some definition =>
      by_cases same : collation = definition.collation
      · subst same
        simp [List.getElem?_map]
        exact option_bind_map_pair _ _ _ _
      · simp [same]

/-- For every list, optional function and function: the first result of the mapped results is the first result,
mapped. Proof sketch: induction over the list. -/
theorem List.findSome?_option_map {α β γ : Type} (step : α → Option β) (change : β → γ) (items : List α) :
    items.findSome? (fun item => (step item).map change) = (items.findSome? step).map change := by
  induction items with
  | nil => simp
  | cons item rest ih => cases hold : step item <;> simp [hold, ih]

/-- For every indexes, child columns and function: the parent key of the primary key that pairs the child
columns with the parent columns pairs the moved child columns with them, when the key is found. Proof sketch:
{lit}`List.zip_map_left`. -/
theorem primaryKey_zip_mapColumns (indexes : List (Bool × List (Nat × Collation))) (columns : List Nat)
    (move : Nat → Nat) :
    ((indexes.find? (·.1)).bind fun entry =>
        if entry.2.length = columns.length then
          some (ParentKey.columns ((columns.map move).zip (entry.2.map (·.1)))) else none) =
      ((indexes.find? (·.1)).bind fun entry =>
        if entry.2.length = columns.length then some (ParentKey.columns (columns.zip (entry.2.map (·.1)))) else none).map
          (ParentKey.mapChildren move) := by
  cases indexes.find? (·.1) with
  | none => rfl
  | some found =>
    by_cases lengths : found.2.length = columns.length
    · simp [lengths, ParentKey.mapChildren, List.zip_map_left]
    · simp [lengths]

/-- For every list, lookup of the pairs of a parent key and function: the first parent key of columns whose child
positions were moved is the first parent key of columns, moved. Proof sketch: {name}`List.findSome?_option_map`. -/
theorem findSome?_columns_map {α : Type} (items : List α) (look : α → Option (List (Nat × Nat))) (move : Nat → Nat) :
    items.findSome? (fun item => (look item).map fun pairs =>
        ParentKey.columns (pairs.map fun pair => (move pair.1, pair.2))) =
      (items.findSome? fun item => (look item).map ParentKey.columns).map (ParentKey.mapChildren move) := by
  rw [← List.findSome?_option_map]
  congr 1
  funext item
  cases look item <;> rfl

/-- For every catalog, position, parent table, key and function: the parent key of the key of the moved child
columns is the parent key of the key, with the child positions moved. Proof sketch: the choice reads the child
columns only by their number and by the place of a referenced name; the rowid key and the key of the primary key
are decided by the number, the pairs of the primary key zip the child columns, and the pairs of a named key come
from {name}`matchIndex_mapColumns`. -/
theorem Catalog.parentKey_mapColumns (catalog : Catalog) (position : Nat) (parent : CatalogTable)
    (key : ForeignKey) (move : Nat → Nat) :
    catalog.parentKey position parent (key.mapColumns move) =
      (catalog.parentKey position parent key).map (ParentKey.mapChildren move) := by
  obtain ⟨table, columns, referenced, onDelete, onUpdate, deferred⟩ := key
  unfold Catalog.parentKey
  simp only [ForeignKey.mapColumns, List.length_map]
  split <;> simp_all [ParentKey.mapChildren, Function.comp_def]
  all_goals
    have e : ∀ R, ForeignKey.mk table (columns.map move) R onDelete onUpdate deferred =
        ForeignKey.mapColumns move (ForeignKey.mk table columns R onDelete onUpdate deferred) := fun _ => rfl
    try simp only [e, matchIndex_mapColumns, Option.map_map, Function.comp_def]
  all_goals
    split <;> rename_i condition <;> simp [ParentKey.mapChildren, primaryKey_zip_mapColumns, findSome?_columns_map]

/-- For every catalog, key and function: the parent that the key of the moved child columns finds is the parent
that the key finds, with the child positions moved. Proof sketch: the lookup of the parent table reads the name of
the key only, and the parent key is {name}`Catalog.parentKey_mapColumns`. -/
theorem Catalog.parentLink_mapColumns (catalog : Catalog) (key : ForeignKey) (move : Nat → Nat) :
    catalog.parentLink (key.mapColumns move) = (catalog.parentLink key).mapChildren move := by
  unfold Catalog.parentLink
  simp only [show (key.mapColumns move).table = key.table from rfl, Catalog.parentKey_mapColumns]
  cases hold : catalog.findTable key.table with
  | none =>
    cases view : catalog.findView key.table with
    | none => simp [ParentLink.mapChildren]
    | some found => simp [ParentLink.mapChildren]
  | some found =>
    cases hkey : catalog.parentKey found.1 found.2 key <;> simp [ParentLink.mapChildren, hkey]

/-- For every foreign key and function, only the child column list changes.
Proof sketch: unfold {name}`ForeignKey.mapColumns`. -/
theorem ForeignKey.mapColumns_eq (move : Nat → Nat) (key : ForeignKey) :
    key.mapColumns move = { key with columns := key.columns.map move } := by rfl

/-- For every table, the foreign keys on columns in column order precede those on the table.
Proof sketch: unfold {name}`CatalogTable.allForeignKeys`. -/
theorem CatalogTable.allForeignKeys_eq (table : CatalogTable) :
    table.allForeignKeys = table.columns.flatMap (·.foreignKeys) ++ table.foreignKeys := by rfl

/-! The columns a catalog lookup selects from a foreign key declaration. -/


/-- Every member of a successful optional map comes from an input member.
Proof sketch: induct on the input and split the head and tail results. -/
private theorem mapM_some_mem {α β : Type} (f : α → Option β) : ∀ {items : List α} {values : List β},
    items.mapM f = some values → ∀ value ∈ values, ∃ item ∈ items, f item = some value := by
  intro items
  induction items with
  | nil => intro values result; simp only [List.mapM_nil, pure, Option.some.injEq] at result; subst values; simp
  | cons first rest induction =>
    intro values result value member
    simp only [List.mapM_cons, bind, Option.bind] at result
    cases head : f first with
    | none => simp [head] at result
    | some found =>
      cases tail : rest.mapM f with
      | none => simp [head, tail] at result
      | some later =>
        simp only [head, tail, pure, Option.some.injEq] at result
        subst values
        rcases List.mem_cons.mp member with same | inside
        · subst value; exact ⟨first, by simp, head⟩
        · obtain ⟨item, inside, mapped⟩ := induction tail value inside
          exact ⟨item, by simp [inside], mapped⟩

/-- For every successful explicit index mapping, each selected child position belongs to
the declaration. Repeated positions are retained. Proof sketch: each match selects one
declaration position through the referenced-name index. -/
theorem matchIndex_child_mem {parent : CatalogTable} {key : ForeignKey} {index : List (Nat × Collation)}
    {pairs : List (Nat × Nat)} (matched : matchIndex parent key index = some pairs) {pair : Nat × Nat}
    (member : pair ∈ pairs) : pair.1 ∈ key.columns := by
  unfold matchIndex at matched
  split at matched
  · cases matched
  · obtain ⟨⟨column, collation⟩, _, mapped⟩ := mapM_some_mem _ matched pair member
    dsimp only at mapped
    cases definition : parent.columns[column]? with
    | none => simp [definition] at mapped
    | some defined =>
      simp only [definition, bind, Option.bind] at mapped
      split at mapped
      · cases mapped
      · cases place : key.referenced.findIdx? (·.sameName defined.name) with
        | none => simp [place] at mapped
        | some position =>
          cases child : key.columns[position]? with
          | none => simp [place, child] at mapped
          | some childPosition =>
            simp only [place, child, pure, Option.some.injEq] at mapped
            subst pair
            exact List.mem_of_getElem? child

/-- Every pair in an explicit index mapping identifies an existing parent column
named by the declaration's nonempty reference list. Proof sketch: recover the
input column of the successful map and the name found by the index search. -/
theorem matchIndex_parent_named {parent : CatalogTable} {key : ForeignKey} {index : List (Nat × Collation)}
    {pairs : List (Nat × Nat)} (matched : matchIndex parent key index = some pairs) {pair : Nat × Nat}
    (member : pair ∈ pairs) :
    ∃ column, parent.columns[pair.2]? = some column ∧ key.referenced.isEmpty = false ∧
      key.referenced.any (·.sameName column.name) = true := by
  unfold matchIndex at matched
  split at matched
  · cases matched
  · obtain ⟨⟨column, collation⟩, _, mapped⟩ := mapM_some_mem _ matched pair member
    dsimp only at mapped
    cases definition : parent.columns[column]? with
    | none => simp [definition] at mapped
    | some defined =>
      simp only [definition, bind, Option.bind] at mapped
      split at mapped
      · cases mapped
      · cases place : key.referenced.findIdx? (·.sameName defined.name) with
        | none => simp [place] at mapped
        | some position =>
          cases child : key.columns[position]? with
          | none => simp [place, child] at mapped
          | some childPosition =>
            simp only [place, child, pure, Option.some.injEq] at mapped
            subst pair
            have nonempty : key.referenced.isEmpty = false := by
              cases names : key.referenced with
              | nil => simp [names] at place
              | cons first rest => rfl
            obtain ⟨below, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp place
            have found : key.referenced.any (·.sameName defined.name) = true := List.any_eq_true.mpr ⟨key.referenced[position], List.getElem_mem below, named⟩
            exact ⟨defined, definition, nonempty, found⟩

/-- For every selected parent key and child position in its projection, the position
belongs to the foreign-key declaration. Proof sketch: rowid selection takes one declared
position; implicit keys zip declarations; explicit keys use {name}`matchIndex_child_mem`. -/
theorem Catalog.parentKey_child_mem {catalog : Catalog} {position : Nat} {parent : CatalogTable} {key : ForeignKey}
    {selected : ParentKey} (found : catalog.parentKey position parent key = some selected)
    {childPosition : Nat} (member : childPosition ∈ childPositions { child := 0, key, parent := .located position selected } selected) :
    childPosition ∈ key.columns := by
  unfold Catalog.parentKey at found
  extract_lets aliasNamed indexes at found
  split at found
  · cases found
    exact List.mem_of_mem_take member
  · split at found
    · rename_i implicit
      cases index : indexes.find? (·.1) with
      | none => simp [index] at found
      | some item =>
        simp only [index, Option.bind_some] at found
        split at found
        · cases found
          obtain ⟨pair, paired, same⟩ := List.mem_map.mp member
          subst childPosition
          exact List.of_mem_zip paired |>.1
        · cases found
    · obtain ⟨pairs, matched, equal⟩ := Option.map_eq_some_iff.mp found
      subst selected
      obtain ⟨pair, paired, same⟩ := List.mem_map.mp member
      subst childPosition
      obtain ⟨index, _, matchFound⟩ := List.exists_of_findSome?_eq_some matched
      exact matchIndex_child_mem matchFound paired

/-- For every link with its catalog-selected located parent, each selected child target
belongs to its declaration. Missing and mismatched parents are outside this law.
Proof sketch: unpack parent selection and apply {name}`Catalog.parentKey_child_mem`. -/
theorem Catalog.parentLink_child_mem {catalog : Catalog} {link : ForeignKeyLink} {position : Nat} {selected : ParentKey}
    (choice : link.parent = catalog.parentLink link.key) (located : link.parent = .located position selected)
    {childPosition : Nat} (member : childPosition ∈ childPositions link selected) : childPosition ∈ link.key.columns := by
  rw [choice] at located
  unfold Catalog.parentLink at located
  split at located
  · split at located <;> cases located
  · rename_i parentPosition parent found
    split at located
    · rename_i key chosen
      cases located
      exact Catalog.parentKey_child_mem chosen member
    · cases located

/-- For every key: the key with its child columns mapped by the identity is the key. Proof sketch: unfolding the
mapping leaves the identity map over the child columns. -/
@[simp] theorem ForeignKey.mapColumns_id (key : ForeignKey) : key.mapColumns id = key := by
  simp [ForeignKey.mapColumns]

/-- For every link and function: moving the child positions of a parent link keeps whether it is located. Proof
sketch: each constructor of the link keeps its own classification when the positions move. -/
@[simp] theorem ParentLink.isLocated_mapChildren (link : ParentLink) (move : Nat → Nat) :
    (link.mapChildren move).isLocated = link.isLocated := by
  cases link <;> rfl

/-- A located parent cannot be a mismatch for any name.
Proof sketch: A located parent and a mismatch have different constructors. -/
theorem ParentLink.ne_mismatch_of_located {parent : ParentLink}
    (located : parent.isLocated = true) (name) : parent ≠ .mismatch name := by
  rintro rfl
  contradiction

/-- For every mapping, child position and foreign key, the link keeps the position
and key and uses the parent selected by the mapping. Proof sketch: unfold the link. -/
theorem ForeignKeyMapping.link_eq (mapping : ForeignKeyMapping) (child : Nat) (key : ForeignKey) :
    mapping.link child key = { child, key, parent := mapping.parent child key } := by rfl

/-- For every catalog, child position and foreign key, the catalog mapping selects
the parent given by {name}`Catalog.parentLink` for that key. Proof sketch: unfold the mapping. -/
theorem Catalog.foreignKeyMapping_parent (catalog : Catalog) (child : Nat) (key : ForeignKey) :
    catalog.foreignKeyMapping.parent child key = catalog.parentLink key := by rfl

/-- The child columns that a link reads: the selected projection of a located parent
({name}`childPositions`), else the declaration columns, as {lit}`ForeignKeyLink.hasNull` reads
them. -/
def ForeignKeyLink.childReads (link : ForeignKeyLink) : List Nat :=
  match link.parent with
  | .located _ key => childPositions link key
  | .missing | .mismatch _ => link.key.columns

/-- Whether a parent key reads only the parent columns below the width: a rowid key reads no
column, and a key of columns reads the parent position of each pair. -/
def ParentKey.ReadsBelow (width : Nat) : ParentKey → Prop
  | .rowid => True
  | .columns pairs => ∀ pair ∈ pairs, pair.2 < width

/-- A located parent determines the child projection. Otherwise the declaration supplies it.
Proof sketch: expand the child projection. -/
theorem ForeignKeyLink.childReads_eq (link : ForeignKeyLink) :
    link.childReads = match link.parent with
      | .located _ key => childPositions link key
      | .missing | .mismatch _ => link.key.columns := by rfl

/-- A composite key reads only existing parent cells exactly when each parent index is in bounds.
Proof sketch: reduce the column case of the key predicate. -/
theorem ParentKey.readsBelow_columns_iff (width : Nat) (pairs : List (Nat × Nat)) :
    ParentKey.ReadsBelow width (.columns pairs) ↔ ∀ pair ∈ pairs, pair.2 < width := by rfl

/-- For every shape, column and key: the key is a declaration of the shape with the column appended
exactly when it is a declaration of the shape or of the column. Proof sketch: the declarations are
those of the columns, then those of the table constraints. -/
theorem CatalogTable.mem_allForeignKeys_appendColumn (shape : CatalogTable) (column : CatalogColumn)
    (key : ForeignKey) :
    key ∈ ({shape with columns := shape.columns ++ [column]} : CatalogTable).allForeignKeys ↔
      key ∈ shape.allForeignKeys ∨ key ∈ column.foreignKeys := by
  simp only [CatalogTable.allForeignKeys_eq, List.flatMap_append, List.flatMap_singleton, List.mem_append]
  constructor
  · rintro ((inColumns | inNew) | inTable)
    · exact .inl (.inl inColumns)
    · exact .inr inNew
    · exact .inl (.inr inTable)
  · rintro ((inColumns | inTable) | inNew)
    · exact .inl (.inl inColumns)
    · exact .inr inTable
    · exact .inl (.inr inNew)

/-- For every position map and parent link, transport moves the position of a
located or mismatched parent and preserves a missing parent. Proof sketch: split
on the three kinds of parent link. -/
theorem ParentLink.transport_eq (move : Nat → Nat) (link : ParentLink) :
    link.transport move = match link with
    | .located position key => .located (move position) key
    | .mismatch position => .mismatch (move position)
    | .missing => .missing := by
  cases link <;> rfl

/-- For every position and parent key, the link located there passes the location test.
Proof sketch: the test reduces to true for this constructor. -/
@[simp] theorem ParentLink.isLocated_located (position : Nat) (key : ParentKey) :
    (ParentLink.located position key).isLocated = true := by rfl

end Belay.Sqlite.Model
