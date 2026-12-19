module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! The declarative rules of name resolution, close to SQLite's documentation, and
the theorems that {lit}`Belay.Sqlite.Model.resolve` meets them for all inputs. A reviewer
reads the rules here; the theorems connect them to the algorithm. -/

namespace Belay.Sqlite.Model

/-- The first-match rule of a search: the element at the position passes the test,
and no earlier element passes it. -/
def FirstMatch (test : α → Bool) (items : List α) (position : Nat) (found : α) : Prop :=
  items[position]? = some found ∧ test found = true ∧
    ∀ earlier < position, ∀ item, items[earlier]? = some item → test item = false

/-- For every test, list, position and element, {name}`findPosition` returns the
position and element exactly when they satisfy {name}`FirstMatch`. Proof sketch:
induction on the list; the head either passes the test (position zero) or fails
it, and then every position moves by one. -/
theorem findPosition_eq_some_iff (test : α → Bool) (items : List α) (position : Nat) (found : α) :
    findPosition test items = some (position, found) ↔ FirstMatch test items position found := by
  induction items generalizing position with
  | nil => simp [findPosition, FirstMatch]
  | cons head rest ih =>
    by_cases passes : test head = true
    · have earliest : ∀ found', FirstMatch test (head :: rest) position found' → position = 0 := by
        intro found' ⟨_, _, earlier⟩
        cases position with
        | zero => rfl
        | succ p => exact absurd (earlier 0 (Nat.succ_pos p) head rfl) (by simp [passes])
      constructor
      · intro h
        simp only [findPosition, passes, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, passes, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · intro match_
        have zero := earliest found match_
        subst zero
        obtain ⟨atPosition, _, _⟩ := match_
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atPosition
        subst atPosition
        simp [findPosition, passes]
    · have fails : test head = false := by simpa using passes
      constructor
      · intro h
        simp only [findPosition, fails, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, f⟩, inner, outer⟩ := h
        simp only [Prod.mk.injEq] at outer
        obtain ⟨rfl, rfl⟩ := outer
        obtain ⟨atPosition, ok, earlier⟩ := (ih p).mp inner
        refine ⟨by simpa using atPosition, ok, fun e he item hi => ?_⟩
        cases e with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact fails
        | succ e => exact earlier e (by omega) item (by simpa using hi)
      · intro ⟨atPosition, ok, earlier⟩
        cases position with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atPosition
          subst atPosition; simp [fails] at ok
        | succ position =>
          simp only [findPosition, fails, Bool.false_eq_true, ite_false, Option.map_eq_some_iff]
          refine ⟨(position, found), (ih position).mpr ⟨by simpa using atPosition, ok, fun e he item hi =>
            earlier (e + 1) (by omega) item (by simpa using hi)⟩, rfl⟩

/-- The column reference rule ({lit}`lang_expr.html`, "Column Names"; SQLite's
{lit}`sqlite3ColumnIndex`): a name refers to the column at a position when that
column's ASCII-folded name equals the folded name, and no earlier column has it. -/
def ColumnReference (columns : List CatalogColumn) (name : Identifier) (position : Nat) : Prop :=
  ∃ column, columns[position]? = some column ∧
    column.name.folded = name.folded ∧
    ∀ earlier < position, ∀ other, columns[earlier]? = some other →
      other.name.folded ≠ name.folded

/-- For all columns, names and positions: {name}`columnPosition` gives the position
exactly when {name}`ColumnReference` holds for it. -/
theorem columnPosition_eq_some_iff (columns : List CatalogColumn) (name : Identifier) (position : Nat) :
    columnPosition columns name = some position ↔ ColumnReference columns name position := by
  simp only [columnPosition, Option.map_eq_some_iff, Prod.exists, findPosition_eq_some_iff,
    FirstMatch, ColumnReference, Identifier.sameName_eq, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨_, column, match_, rfl⟩; exact ⟨column, match_⟩
  · rintro ⟨column, match_⟩; exact ⟨position, column, match_, rfl⟩

/-- For every list of columns, name and found position, the position is below the number of
columns ({name}`columnPosition`). Proof sketch: it is the position of {name}`findPosition`, which
is below the length ({name}`findPosition_lt`). -/
theorem columnPosition_lt {columns : List CatalogColumn} {name : Identifier} {index : Nat}
    (found : columnPosition columns name = some index) : index < columns.length := by
  obtain ⟨⟨position, column⟩, search, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  exact findPosition_lt search

/-- A matching first column wins. Otherwise every later match moves one place.
Proof sketch: expand the search at the head and inspect its result on the tail. -/
theorem columnPosition_cons (column : CatalogColumn) (columns : List CatalogColumn) (name : Identifier) :
    columnPosition (column :: columns) name =
      if column.name.sameName name then some 0 else (columnPosition columns name).map Nat.succ := by
  unfold columnPosition
  rw [findPosition]
  split
  · rfl
  · cases findPosition (fun entry : CatalogColumn => entry.name.sameName name) columns <;> rfl

/-! Proofs about lookup in the catalog namespace for clients reasoning about schema changes. -/


/-- A name that finds a physical table cannot also find a view. Proof sketch:
both lookups read the same first object in their shared namespace. -/
theorem Catalog.findView_none_of_table {catalog : Catalog} {name : Identifier}
    {position : Nat} {table : CatalogTable} (found : catalog.findTable name = some (position, table)) :
    catalog.findView name = none := by
  unfold Catalog.findTable at found
  unfold Catalog.findView
  split at found <;> simp_all

/-- Column checks precede table checks and keep column order.
Proof sketch: expand the catalog's list of checks. -/
theorem CatalogTable.allChecks_eq (table : CatalogTable) :
    table.allChecks = table.columns.flatMap (·.checks) ++ table.checks := by rfl

/-- An undeclared column has BLOB affinity.
Proof sketch: the default strict type is absent and the declared type is absent. -/
theorem CatalogColumn.affinity_undeclared (name : Identifier) :
    ({ name, declaredType := none } : CatalogColumn).affinity = .blob := by rfl

/-- Every column uses BLOB affinity for STRICT ANY and otherwise uses the affinity
of its declared type. Proof sketch: unfold {lit}`CatalogColumn.affinity`. -/
theorem CatalogColumn.affinity_eq (column : CatalogColumn) :
    column.affinity = if column.strictType == some .any then .blob else affinityOf column.declaredType := by rfl

/-! Drops preserve name uniqueness. An empty drop preserves the whole database. -/


/-- For every catalog and list of positions, the folded names of {name}`Catalog.drop` are a
sublist of the folded names of the catalog: a drop removes names and adds none. Proof
sketch: the folded names of the catalog are those of its {lit}`zipIdx`; a drop filters that
list and keeps each name, so its names are the map of a filtered list, a sublist. -/
theorem Catalog.foldedNames_drop_sublist (catalog : Catalog) (positions : List Nat) :
    (catalog.drop positions).foldedNames.Sublist catalog.foldedNames := by
  have kind : ∀ entry : CatalogEntry, (entry.afterDrop positions).isTrigger = entry.isTrigger := by
    intro entry; cases entry <;> rfl
  have whole : ((catalog.zipIdx.filter fun (pair : CatalogObject × Nat) => !pair.1.isTrigger).map
      fun (pair : CatalogObject × Nat) => pair.1.name.folded) = catalog.foldedNames := by
    simp only [Catalog.foldedNames]
    conv => rhs; rw [← List.zipIdx_map_fst 0 catalog]
    rw [List.filter_map, List.map_map]
    rfl
  rw [← whole]
  simp only [Catalog.drop, Catalog.foldedNames, List.filter_map, List.map_map]
  have same : ((fun (object : CatalogObject) => !object.isTrigger) ∘ fun (pair : CatalogObject × Nat) =>
      ({ pair.1 with entry := pair.1.entry.afterDrop positions } : CatalogObject)) =
      fun (pair : CatalogObject × Nat) => !pair.1.isTrigger := by
    funext pair; simp only [Function.comp, CatalogObject.isTrigger, kind]
  rw [same]
  exact (List.filter_sublist.filter _).map _

/-- For every catalog with unique folded names and every list of positions,
{name}`Catalog.drop` keeps the folded names unique. Proof sketch: a sublist of a list without
duplicates has none ({name}`Catalog.foldedNames_drop_sublist`). -/
theorem Catalog.NamesUnique.drop {catalog : Catalog} (unique : catalog.NamesUnique) (positions : List Nat) :
    (catalog.drop positions).NamesUnique :=
  (Catalog.foldedNames_drop_sublist catalog positions).nodup unique

/-- Every entry is unchanged by a drop of no positions. Proof sketch: only an index changes, and
{name}`keptBelow` of no positions keeps every position below it, so its table stays. -/
theorem CatalogEntry.afterDrop_nil (entry : CatalogEntry) : entry.afterDrop [] = entry := by
  have all (list : List Nat) : list.filter (fun _ => true) = list := List.filter_eq_self.mpr fun _ _ => rfl
  cases entry <;> simp [CatalogEntry.afterDrop, keptBelow, all]

/-- Every catalog is unchanged by a drop of no positions. Proof sketch: the filter keeps every
object, {name}`CatalogEntry.afterDrop_nil` keeps each entry, and the first components of the
indexed list are the list. -/
theorem Catalog.drop_nil (catalog : Catalog) : catalog.drop [] = catalog := by
  have all : catalog.zipIdx.filter (fun _ => true) = catalog.zipIdx := List.filter_eq_self.mpr fun _ _ => rfl
  simp only [Catalog.drop, List.contains_nil, Bool.not_false, all, CatalogEntry.afterDrop_nil]
  conv => rhs; rw [← List.zipIdx_map_fst 0 catalog]

/-- Every database is unchanged by a drop of no positions. Proof sketch: {name}`Catalog.drop_nil`
for the catalog; the filter keeps every row list, in order. -/
theorem Database.drop_nil (database : Database) : database.drop [] = database := by
  have all : database.rows.zipIdx.filter (fun _ => true) = database.rows.zipIdx :=
    List.filter_eq_self.mpr fun _ _ => rfl
  simp [Database.drop, Catalog.drop_nil, all, List.zipIdx_map_fst]

/-! An appended match is the first match if the original lookup failed. -/


/-- For every test, list and item: if {name}`findPosition` finds nothing in the
list and the test accepts the item, it finds the item after the list. The proof
inducts over the list: the test rejects each head, so each step adds one to the
position, and the empty prefix finds the item at position zero. -/
theorem findPosition_append_none {test : α → Bool} {items : List α} (absent : findPosition test items = none)
    (accepted : test item = true) : findPosition test (items ++ [item]) = some (items.length, item) := by
  induction items with
  | nil => simp [findPosition, accepted]
  | cons head rest ih =>
    simp only [findPosition] at absent
    split at absent
    · cases absent
    · rename_i rejected
      have tail := ih (by simpa using absent)
      simp [findPosition, List.cons_append, rejected, tail]

/-! Appending an item that fails the test preserves the result of a lookup. -/


/-- For every test, list and appended item that the test rejects: the search over the longer
list finds what the search over the list finds. Proof sketch: induction on the list.
The appended item fails the test in the empty case. A matching head ends both searches.
Otherwise the induction hypothesis applies to the tail. -/
theorem findPosition_append_single_rejected {α : Type} {test : α → Bool} (items : List α) {item : α}
    (rejected : test item = false) :
    findPosition test (items ++ [item]) = findPosition test items := by
  induction items with
  | nil => simp [findPosition, rejected]
  | cons head rest ih =>
    by_cases hit : test head = true
    · simp [findPosition, hit]
    · simp only [List.cons_append, findPosition, hit, Bool.false_eq_true, ↓reduceIte, ih]

/-! An extra item that fails the test preserves a failed lookup. -/


/-- For every test, list and item: if the test finds no element of the list and rejects the item,
it finds no element of the list with the item appended. In plain words, appending a rejected item
cannot create a match. Proof sketch: induction on the list; the head is rejected, as is the appended
item. -/
theorem findPosition_append_rejected {α : Type} {test : α → Bool} {items : List α} {item : α}
    (absent : findPosition test items = none) (rejected : test item = false) :
    findPosition test (items ++ [item]) = none := by
  induction items with
  | nil => simp [findPosition, rejected]
  | cons head rest ih =>
    by_cases hit : test head = true
    · simp [findPosition, hit] at absent
    · have restAbsent : findPosition test rest = none := by simpa [findPosition, hit] using absent
      simpa [findPosition, hit] using ih restAbsent

/-! A lookup fails if and only if every item fails its test. -/


/-- For every test and list, {name}`findPosition` finds nothing exactly when every
element fails the test. Proof sketch: induction on the list; a passing head is found
at position zero, and a failing head leaves the search to the tail. -/
theorem findPosition_eq_none_iff (test : α → Bool) (items : List α) :
    findPosition test items = none ↔ ∀ item ∈ items, test item = false := by
  induction items with
  | nil => simp [findPosition]
  | cons head rest ih =>
    by_cases passes : test head = true
    · simp [findPosition, passes]
    · simp [findPosition, passes, ih]

/-! The unique-names rule of the catalog, and the theorems that resolution keeps it. -/


/-- For every catalog and name, {name}`Catalog.find` finds nothing exactly when the
folded name is not among the catalog's folded names. Proof sketch: rewrite with
{name}`findPosition_eq_none_iff`; the folded-name test fails for every object exactly
when the folded name is not in the mapped list. -/
theorem Catalog.find_eq_none_iff (catalog : Catalog) (name : Identifier) :
    catalog.find name = none ↔ name.folded ∉ catalog.foldedNames := by
  rw [Catalog.find, findPosition_eq_none_iff, Catalog.foldedNames]
  constructor
  · intro all named
    obtain ⟨object, kept, same⟩ := List.mem_map.mp named
    obtain ⟨member, live⟩ := List.mem_filter.mp kept
    have := all object member
    simp_all [Identifier.sameName_eq]
  · intro absent object member
    cases trigger : object.isTrigger
    · have different : object.name.folded ≠ name.folded := fun same =>
        absent (List.mem_map.mpr ⟨object, List.mem_filter.mpr ⟨member, by simp [trigger]⟩, same⟩)
      simp [Identifier.sameName_eq, different]
    · simp

/-- For every catalog, name, position and object that {name}`Catalog.find` returns, the object
is not a trigger: triggers have a namespace of their own. Proof sketch:
{name}`findPosition_eq_some_iff` gives the lookup test of the found object, and its second
conjunct is that the object is not a trigger. -/
theorem Catalog.find_not_trigger (catalog : Catalog) (name : Identifier) (position : Nat) (object : CatalogObject)
    (found : catalog.find name = some (position, object)) : object.isTrigger = false := by
  have ⟨_, test, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp found
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at test
  exact test.2

/-- For every catalog, name, position and table entry that {name}`Catalog.findTable`
returns, the catalog has an object at that position with the table entry, whose
folded name is the folded given name. Proof sketch: the result comes from
{name}`Catalog.find`, and {name}`findPosition_eq_some_iff` gives the object at the
position and its passing name test. -/
theorem Catalog.findTable_some (catalog : Catalog) (name : Identifier) (position : Nat) (table : CatalogTable)
    (found : catalog.findTable name = some (position, table)) :
    ∃ object, catalog[position]? = some object ∧ object.entry = .table table ∧
      object.name.folded = name.folded := by
  unfold Catalog.findTable at found
  split at found <;> try contradiction
  rename_i object_position object_name hfind
  cases found
  have ⟨atPosition, test, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp hfind
  simp only [Identifier.sameName_eq, Bool.and_eq_true, beq_iff_eq] at test
  exact ⟨_, atPosition, rfl, test.1⟩

/-- For every successful view lookup, its catalog position contains that view
definition. Proof sketch: unpack the shared named-object search and recover its
position with {name}`findPosition_eq_some_iff`. -/
theorem Catalog.findView_some {catalog : Catalog} {name : Identifier} {position : Nat}
    {view : CatalogView} (found : catalog.findView name = some (position, view)) :
    ∃ object, catalog[position]? = some object ∧ object.entry = .view view := by
  unfold Catalog.findView at found
  split at found <;> try contradiction
  rename_i place declared hfind
  cases found
  obtain ⟨atPosition, _, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp hfind
  exact ⟨_, atPosition, rfl⟩

/-- For every catalog with unique names, appending an object with an unused name keeps them
unique. Proof sketch: the failed lookup excludes the new folded name from all old names. -/
theorem Catalog.NamesUnique.appendFresh {catalog : Catalog} (unique : catalog.NamesUnique)
    (object : CatalogObject) (unused : catalog.find object.name = none) :
    Catalog.NamesUnique (catalog ++ [object]) := by
    have absent := (Catalog.find_eq_none_iff _ _).mp unused
    unfold Catalog.NamesUnique Catalog.foldedNames at *
    rw [List.filter_append, List.map_append]
    refine List.nodup_append.mpr ⟨unique, ?_, ?_⟩
    · cases kind : object.isTrigger <;> simp [List.filter, kind]
    · intro a inner b appended
      cases kind : object.isTrigger <;> simp [List.filter, kind] at appended
      subst appended
      obtain ⟨x, kept, named⟩ := List.mem_map.mp inner
      intro same
      exact absent (List.mem_map.mpr ⟨x, kept, named.trans same⟩)

/-- How one statement may change the catalog. The catalog is the same; or one object
is appended whose name {name}`Catalog.find` does not find, optionally followed by the new sequence table; or a trigger is appended, whose
name is in a namespace of its own; or the object at a position is replaced by one with the
same name and kind; or the objects at some positions are removed ({name}`Catalog.drop`); or a rename
replaces the catalog by one whose names are unique. -/
inductive CatalogStep (catalog : Catalog) : Catalog → Prop where
  /-- The catalog does not change. -/
  | same : CatalogStep catalog catalog
  /-- One object with an unused name is appended. -/
  | append (object : CatalogObject) (unused : catalog.find object.name = none) :
      CatalogStep catalog (catalog ++ [object])
  /-- The first AUTOINCREMENT table and its sequence table each have a fresh name. -/
  | sequence (name : Identifier) (table : CatalogTable) (fresh : catalog.find name = none)
      (unused : (catalog.createTable name table).find Catalog.sequenceName = none) :
      CatalogStep catalog ((catalog.createTable name table).createTable Catalog.sequenceName Catalog.sequenceTable)
  /-- One trigger is appended (ADR 0018, D5). -/
  | appendTrigger (object : CatalogObject) (trigger : object.isTrigger = true) :
      CatalogStep catalog (catalog ++ [object])
  /-- The object at a position gets another entry and keeps its name. -/
  | replace (position : Nat) (object : CatalogObject) (entry : CatalogEntry)
      (atPosition : catalog[position]? = some object) (kind : entry.isTrigger = object.entry.isTrigger) :
      CatalogStep catalog (catalog.set position { name := object.name, entry := entry })
  /-- The objects at the positions are removed, as DROP does. -/
  | remove (positions : List Nat) : CatalogStep catalog (catalog.drop positions)
  /-- A rename replaces the catalog by one that has unique folded names. -/
  | rewrite (renamed : Catalog) (unique : renamed.NamesUnique) : CatalogStep catalog renamed

/-- For all catalogs related by {name}`CatalogStep`, unique folded names before give
unique folded names after. Proof sketch: an unchanged catalog keeps its names; an
appended object has a folded name outside the list, by
{name}`Catalog.find_eq_none_iff`; a replaced object keeps its name, so the list of
folded names is the same; a removal keeps a sublist of the names
({name}`Catalog.NamesUnique.drop`); a rewrite carries the fact. -/
theorem CatalogStep.namesUnique (step : CatalogStep catalog after) (unique : catalog.NamesUnique) :
    after.NamesUnique := by
  cases step with
  | same => exact unique
  | rewrite _ renamed => exact renamed
  | remove positions => exact unique.drop positions
  | append object unused => exact unique.appendFresh object unused
  | sequence name table fresh unused =>
    exact (unique.appendFresh { name, entry := .table table } fresh).appendFresh
      { name := Catalog.sequenceName, entry := .table Catalog.sequenceTable } unused
  | appendTrigger object trigger =>
    unfold Catalog.NamesUnique Catalog.foldedNames at *
    simpa [List.filter, trigger] using unique
  | replace position object entry atPosition kind =>
    have names : Catalog.foldedNames (catalog.set position { name := object.name, entry := entry }) =
        catalog.foldedNames := by
      unfold Catalog.foldedNames
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp atPosition
      rw [List.set_eq_take_append_cons_drop]
      simp only [bound, ↓reduceIte]
      conv => rhs; rw [← List.take_append_drop position catalog, List.drop_eq_getElem_cons bound, value]
      simp only [List.filter_append, List.filter_cons, CatalogObject.isTrigger, kind, List.map_append]
      split <;> simp
    simpa [Catalog.NamesUnique, names] using unique

/-- A view with a fresh name is a single catalog append.
Proof sketch: Use the append case with the view object and the failed name lookup. -/
theorem CatalogStep.createView {catalog : Catalog} {name : Identifier} (view : CatalogView)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createView name view) :=
  .append { name, entry := .view view } fresh

/-- Creating a trigger appends one trigger object to the catalog.
Proof sketch: Use the trigger append case, which needs no fresh table name. -/
theorem CatalogStep.createTrigger (catalog : Catalog) (name : Identifier) (trigger : CatalogTrigger) :
    CatalogStep catalog (catalog.createTrigger name trigger) :=
  .appendTrigger { name, entry := .trigger trigger } rfl

/-- Creating a table with a fresh name appends one table object.
Proof sketch: Use the append case with the table object and the failed name lookup. -/
theorem CatalogStep.createTable {catalog : Catalog} {name : Identifier} (table : CatalogTable)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createTable name table) :=
  .append { name, entry := .table table } fresh

/-- Creating an index with a fresh name appends one index object.
Proof sketch: Use the append case with the index object and the failed name lookup. -/
theorem CatalogStep.createIndex {catalog : Catalog} {name : Identifier} (index : CatalogIndex)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createIndex name index) :=
  .append { name, entry := .index index } fresh

/-- Adding a column to a table found by name replaces its entry at the same position. -/
theorem CatalogStep.addColumn {catalog : Catalog} {name : Identifier} {position : Nat}
    {table : CatalogTable} (column : CatalogColumn) (found : catalog.findTable name = some (position, table)) :
    CatalogStep catalog (catalog.addColumn position column) := by
  obtain ⟨⟨name, entry⟩, atPosition, eq, _⟩ := Catalog.findTable_some _ _ _ _ found
  cases eq
  simp only [Catalog.addColumn, atPosition]
  exact .replace _ _ _ atPosition rfl

/-! Adding columns after a match preserves the position of the column. -/


/-- For every column list, name, position and appended columns: if the name is found at the position in
the column list, it is found there after the columns are appended. In plain words, the first matching old
column still precedes the appended columns. Proof sketch: recover the successful search and apply its
append law ({name}`findPosition_append`). -/
theorem columnPosition_append {columns : List CatalogColumn} {name : Identifier} {position : Nat}
    (found : columnPosition columns name = some position) (extra : List CatalogColumn) :
    columnPosition (columns ++ extra) name = some position := by
  obtain ⟨pair, located, equal⟩ := Option.map_eq_some_iff.mp found
  simp only [columnPosition, findPosition_append extra located, Option.map_some, equal]

/-- For every column list, name and appended column: if no old column has the name and the appended
column has it ({name}`Identifier.sameName`), the name is found at the old width after the column is
appended. Proof sketch: the absent prefix and the matching final name satisfy the first-match search
({name}`findPosition_append_none`). -/
theorem columnPosition_append_new {columns : List CatalogColumn} {name : Identifier} {column : CatalogColumn}
    (fresh : columnPosition columns name = none) (named : column.name.sameName name = true) :
    columnPosition (columns ++ [column]) name = some columns.length := by
  have absent : findPosition (fun column => column.name.sameName name) columns = none := by
    simpa only [columnPosition, Option.map_eq_none_iff] using fresh
  simp [columnPosition, findPosition_append_none (item := column) absent named]

/-- If a column name is absent, every existing column fails its name test.
Proof sketch: Remove the optional projection and use the failed position search to rule out each match. -/
theorem columnPosition_absent {columns : List CatalogColumn} {name : Identifier}
    (fresh : (columnPosition columns name).isNone = true) :
    ∀ column ∈ columns, column.name.sameName name = false :=
  (findPosition_eq_none_iff _ _).mp (Option.map_eq_none_iff.mp (Option.isNone_iff_eq_none.mp fresh))

/-! CREATE TRIGGER and the name search of a catalog. A trigger is appended after every other object
and is not in the namespace of tables, so a search for a table by name finds what it found before. -/


/-- Creating a trigger appends one trigger entry at the end of the catalog.
Proof sketch: Expand trigger creation into its catalog append. -/
theorem Catalog.createTrigger_eq (catalog : Catalog) (name : Identifier) (trigger : CatalogTrigger) :
    catalog.createTrigger name trigger = catalog ++ [{ name, entry := .trigger trigger }] := by rfl

/-- For every catalog, table name, trigger name and trigger: the lookup of the table by name after
{name}`Catalog.createTrigger` gives what it gave before. In plain words, creating a trigger changes
no table lookup, whatever the names. Proof sketch: the search finds the same first match in the old
prefix, or finds none in it and none at the appended trigger ({name}`findPosition_append`,
{name}`findPosition_append_rejected`). -/
theorem Catalog.findTable_createTrigger (catalog : Catalog) (name triggerName : Identifier)
    (trigger : CatalogTrigger) :
    (catalog.createTrigger triggerName trigger).findTable name = catalog.findTable name := by
  unfold Catalog.findTable Catalog.find Catalog.createTrigger
  cases located : findPosition (fun object => object.name.sameName name && !object.isTrigger) catalog with
  | some pair => rw [findPosition_append _ located]
  | none =>
    rw [findPosition_append_rejected located (by simp [CatalogObject.isTrigger, CatalogEntry.isTrigger])]

/-- A new table with a fresh name, and its sequence table if absent and needed, form one
catalog step. Proof sketch: the absence test supplies the second fresh name. -/
theorem CatalogStep.createTableWithSequence {catalog : Catalog} {name : Identifier} (table : CatalogTable)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createTableWithSequence name table) := by
  simp only [Catalog.createTableWithSequence]
  split
  · rename_i needs
    exact .sequence name table fresh (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp needs).2)
  · exact .createTable table fresh

end Belay.Sqlite.Model
