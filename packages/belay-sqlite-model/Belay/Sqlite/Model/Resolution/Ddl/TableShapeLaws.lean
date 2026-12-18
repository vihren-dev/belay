module

public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions

public section

set_option doc.verso true

/-! Changing the last element preserves earlier lookups and unchanged projections. -/

namespace Belay.Sqlite.Model

/-- For every list, function and position with at least one element after it, {name}`updateLast` of the list with the function has at the position the element of the list. Proof sketch: induction over the list; only the last element changes.  -/
theorem getElem?_updateLast (items : List α) (change : α → α) {position : Nat} (inside : position + 1 < items.length) :
    (updateLast items change)[position]? = items[position]? := by
  induction items generalizing position with
  | nil => simp at inside
  | cons first rest ih =>
    cases rest with
    | nil => simp at inside
    | cons second more =>
      cases position with
      | zero => simp [updateLast]
      | succ place => simpa [updateLast] using ih (by simpa using inside)

/-- For every list, function that changes an element, and function on the elements whose value the change keeps, the values of the function on {name}`updateLast` of the list with the change are the values of the function on the list. Proof sketch: induction over the list; only the last element changes, and its value is kept.  -/
theorem map_updateLast (items : List α) (change : α → α) (value : α → β) (keeps : ∀ item, value (change item) = value item) :
    (updateLast items change).map value = items.map value := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => simp [updateLast, keeps]
    | cons second more => simpa [updateLast] using ih

/-! The invariant of the table that CREATE TABLE builds (ADR 0022, D3, slice 4): the keys name
columns of the table, the rowid alias is as {lit}`CatalogTable.supported` says, and no two columns
have one folded name. {lit}`ColumnDefinitionShapeLaws` shows that the steps of the resolution keep it,
and {lit}`FinishedTableLaws` gets {lit}`Catalog.Valid` from it. The steps change the columns
without changing their names, types and generated flags ({lit}`CatalogColumn.layout`), so the
transfer lemmas of this file carry the invariant along such a change. -/

/-- The parts of a column that the invariant reads: its name, declared type, strict type and whether
it is generated. A step of the resolution that changes only other parts of the columns keeps the
list of layouts, for example a DEFAULT, a collation, a CHECK or a foreign key. -/
def CatalogColumn.layout (column : CatalogColumn) : Identifier × Option String × Option StrictType × Bool :=
  (column.name, column.declaredType, column.strictType, column.generated.isSome)

/-- The column at the position of the list is not generated and has INTEGER affinity, the column of
a rowid alias. -/
def AliasColumn (columns : List CatalogColumn) (position : Nat) : Prop :=
  ∃ column, columns[position]? = some column ∧ column.generated = none ∧ column.affinity = .integer

/-- For every two columns with one layout, the columns have the same affinity. Proof sketch: the
affinity reads the strict type and the declared type. -/
theorem CatalogColumn.affinity_of_layout {first second : CatalogColumn} (same : first.layout = second.layout) :
    first.affinity = second.affinity := by
  simp only [CatalogColumn.layout, Prod.mk.injEq] at same
  simp only [CatalogColumn.affinity_eq, same.2.1, same.2.2.1]

/-- For every two lists of columns with the same layouts and every position, the alias column of the
first list is the alias column of the second. Proof sketch: the column at the position of the second
list has the layout of the first, which fixes the generated flag and the affinity. -/
theorem AliasColumn.of_layout {old new : List CatalogColumn} {position : Nat} (alias : AliasColumn old position)
    (same : new.map CatalogColumn.layout = old.map CatalogColumn.layout) : AliasColumn new position := by
  obtain ⟨column, found, generated, integer⟩ := alias
  have at_position : (new[position]?).map CatalogColumn.layout = (old[position]?).map CatalogColumn.layout := by
    rw [← List.getElem?_map, ← List.getElem?_map, same]
  rw [found] at at_position
  cases hnew : new[position]? with
  | none => simp [hnew] at at_position
  | some other =>
    simp only [hnew, Option.map_some, Option.some.injEq] at at_position
    refine ⟨other, hnew, ?_, ?_⟩
    · have := congrArg (fun layout => layout.2.2.2) at_position
      simp_all [CatalogColumn.layout]
    · rw [CatalogColumn.affinity_of_layout at_position]
      exact integer

/-- The facts about the keys, the names and the rowid alias that a table needs for
{name}`CatalogTable.supported`, while CREATE TABLE builds it:
* each position of the primary key is below the number of columns;
* each UNIQUE key is not empty and has only positions below the number of columns;
* no two columns have one folded name;
* a rowid alias at a position is the whole primary key, and its column is an alias column
  ({name}`AliasColumn`).

The table need not be complete: the CHECK constraints and the limits are not part of it. -/
structure CatalogTable.Shaped (table : CatalogTable) : Prop where
  /-- Each position of the primary key is below the number of columns. -/
  primaryKey : ∀ position ∈ table.primaryKey, position < table.columns.length
  /-- Each UNIQUE key is not empty and names only columns of the table. -/
  uniqueKeys : ∀ key ∈ table.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < table.columns.length
  /-- No two columns have one folded name. -/
  names : (table.columns.map (·.name.folded)).Nodup
  /-- A rowid alias is the whole primary key, and its column is an alias column. -/
  alias : ∀ position, table.rowidAlias = some position →
    table.primaryKey = [position] ∧ AliasColumn table.columns position

/-- For every table that satisfies {name}`CatalogTable.Shaped` and every table with the same keys, the
same alias, the same number of columns, the same folded names, and an alias column wherever the first
table has one, the second table satisfies it. Proof sketch: each clause of the structure reads
only these parts. -/
theorem CatalogTable.Shaped.of_columns {old new : CatalogTable} (shaped : old.Shaped)
    (length : new.columns.length = old.columns.length)
    (named : new.columns.map (·.name.folded) = old.columns.map (·.name.folded))
    (aliased : ∀ position, old.rowidAlias = some position → AliasColumn old.columns position →
      AliasColumn new.columns position)
    (primaryKey : new.primaryKey = old.primaryKey) (uniqueKeys : new.uniqueKeys = old.uniqueKeys)
    (alias : new.rowidAlias = old.rowidAlias) : new.Shaped := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [primaryKey, length]; exact shaped.primaryKey
  · rw [uniqueKeys, length]; exact shaped.uniqueKeys
  · rw [named]; exact shaped.names
  · intro position found
    rw [alias] at found
    obtain ⟨key, column⟩ := shaped.alias position found
    exact ⟨primaryKey.trans key, aliased position found column⟩

/-- For every table that satisfies {name}`CatalogTable.Shaped` and every table with the same keys,
the same alias and columns with the same layouts, the second table satisfies it. Proof sketch: the
number of columns, their names and the alias column depend only on the layouts. -/
theorem CatalogTable.Shaped.of_layout {old new : CatalogTable} (shaped : old.Shaped)
    (columns : new.columns.map CatalogColumn.layout = old.columns.map CatalogColumn.layout)
    (primaryKey : new.primaryKey = old.primaryKey) (uniqueKeys : new.uniqueKeys = old.uniqueKeys)
    (alias : new.rowidAlias = old.rowidAlias) : new.Shaped := by
  refine shaped.of_columns (by simpa using congrArg List.length columns) ?_
    (fun _ _ column => column.of_layout columns) primaryKey uniqueKeys alias
  have := congrArg (List.map fun (layout : Identifier × Option String × Option StrictType × Bool) =>
    layout.1.folded) columns
  simpa [List.map_map, Function.comp_def, CatalogColumn.layout] using this

/-- For every alias column that is not the last column, and every change of the last column, the column
is still an alias column of the list after {name}`updateLast`. Proof sketch: {name}`getElem?_updateLast`. -/
theorem AliasColumn.updateLast {columns : List CatalogColumn} {position : Nat} (alias : AliasColumn columns position)
    (change : CatalogColumn → CatalogColumn) (inside : position + 1 < columns.length) :
    AliasColumn (Belay.Sqlite.Model.updateLast columns change) position := by
  obtain ⟨column, found, rest⟩ := alias
  exact ⟨column, by rw [getElem?_updateLast columns change inside]; exact found, rest⟩

/-- The strict type and the declared type of a column, which the affinity of the column reads. -/
def CatalogColumn.typing (column : CatalogColumn) : Option StrictType × Option String :=
  (column.strictType, column.declaredType)

/-- Every column of the list with the strict type ANY has the declared type {lit}`ANY`. -/
def AnyDeclared (columns : List CatalogColumn) : Prop :=
  ∀ column ∈ columns, column.strictType = some .any → column.declaredType = some "ANY"

/-- For every two lists of columns with the same list of strict types and declared types: if every column of
the first list with the strict type ANY has the declared type {lit}`ANY`, so has every column of the second
list. Proof sketch: a column of the second list has the strict type and the declared type of a column of
the first list. -/
theorem AnyDeclared.of_typing {old new : List CatalogColumn} (declared : AnyDeclared old)
    (same : new.map CatalogColumn.typing = old.map CatalogColumn.typing) : AnyDeclared new := by
  intro column member strict
  have : column.typing ∈ old.map CatalogColumn.typing := same ▸ List.mem_map_of_mem member
  obtain ⟨other, inOld, equal⟩ := List.mem_map.mp this
  simp only [CatalogColumn.typing, Prod.mk.injEq] at equal
  rw [← equal.2]
  exact declared other inOld (equal.1.trans strict)

/-- For every two lists of columns with the same layouts, the lists have the same strict types and declared types. Proof sketch: the strict type and the declared type are parts of the layout.  -/
theorem typing_eq_of_layout {old new : List CatalogColumn}
    (same : new.map CatalogColumn.layout = old.map CatalogColumn.layout) :
    new.map CatalogColumn.typing = old.map CatalogColumn.typing := by
  have := congrArg (List.map fun (layout : Identifier × Option String × Option StrictType × Bool) =>
    (layout.2.2.1, layout.2.1)) same
  have typing : ∀ columns : List CatalogColumn,
      columns.map CatalogColumn.typing = columns.map fun column => (column.strictType, column.declaredType) :=
    fun _ => rfl
  rw [typing, typing]
  simpa [List.map_map, Function.comp_def, CatalogColumn.layout] using this

/-- For every column with a position in a list whose strict ANY columns have the declared type ANY: if
the column is not generated and its declared type aliases the rowid, the column is an alias column.
Proof sketch: the strict type is not ANY, because then the declared type is {lit}`ANY`, which does not
alias the rowid; so the affinity is the affinity of the declared type, INTEGER
({name}`affinityOf_of_aliasesRowid`). -/
theorem AliasColumn.of_aliasesRowid {columns : List CatalogColumn} {position : Nat} {column : CatalogColumn}
    (found : columns[position]? = some column) (generated : column.generated = none)
    (aliases : aliasesRowid column.declaredType = true) (declared : AnyDeclared columns) :
    AliasColumn columns position := by
  refine ⟨column, found, generated, ?_⟩
  have notAny : (column.strictType == some StrictType.any) = false := by
    cases hstrict : column.strictType with
    | none => rfl
    | some strict =>
      cases strict <;> try rfl
      have := declared column (List.mem_of_getElem? found) hstrict
      simp [this, aliasesRowid_any] at aliases
  simp [CatalogColumn.affinity_eq, notAny, affinityOf_of_aliasesRowid aliases]

/-- The facts that CREATE TABLE keeps while it builds a table:
* the table satisfies {name}`CatalogTable.Shaped`;
* the table is not WITHOUT ROWID;
* every column of the table with the strict type ANY has the declared type {lit}`ANY`. -/
structure CatalogTable.Draft (table : CatalogTable) : Prop where
  /-- The keys, the names and the rowid alias are as CatalogTable.supported needs. -/
  shaped : table.Shaped
  /-- The table is not WITHOUT ROWID. -/
  ordinary : table.withoutRowid = false
  /-- A strict ANY column has the declared type ANY. -/
  declared : AnyDeclared table.columns

/-- The table is a {name}`CatalogTable.Draft` while the constraints of the column that the definition
describes apply: the table has a last column, and its declared type is the reported type of the
definition ({name}`reportedType`). -/
def CatalogTable.Building (definition : Syntax.ColumnDefinition) (table : CatalogTable) : Prop :=
  table.Draft ∧ table.columns.getLast?.map (·.declaredType) = some (reportedType definition.declaredType)

/-- For every table that is building a column and every table with the same strict types and declared
types of the columns, the same folded names, the same number of columns, the same keys, alias and
rowid kind, and an alias column wherever the first table has one, the second table is building the
column. Proof sketch: each fact reads only these parts ({name}`CatalogTable.Shaped.of_columns`). -/
theorem CatalogTable.Building.of_columns {definition : Syntax.ColumnDefinition} {old new : CatalogTable}
    (building : old.Building definition)
    (typing : new.columns.map CatalogColumn.typing = old.columns.map CatalogColumn.typing)
    (named : new.columns.map (·.name.folded) = old.columns.map (·.name.folded))
    (aliased : ∀ position, old.rowidAlias = some position → AliasColumn old.columns position →
      AliasColumn new.columns position)
    (primaryKey : new.primaryKey = old.primaryKey) (uniqueKeys : new.uniqueKeys = old.uniqueKeys)
    (alias : new.rowidAlias = old.rowidAlias) (ordinary : new.withoutRowid = old.withoutRowid) :
    new.Building definition := by
  obtain ⟨⟨shaped, off, declared⟩, last⟩ := building
  have length : new.columns.length = old.columns.length := by
    simpa [CatalogColumn.typing] using congrArg List.length typing
  refine ⟨⟨shaped.of_columns length named aliased primaryKey uniqueKeys alias, ordinary.trans off,
    declared.of_typing typing⟩, ?_⟩
  rw [← last]
  have := congrArg (fun items => items.getLast?.map Prod.snd) typing
  simpa [List.getLast?_map, Option.map_map, Function.comp_def, CatalogColumn.typing] using this

/-- For every table that is building a column and every table with the same layouts of the columns, the same primary key, UNIQUE keys, rowid alias and rowid kind, the second table is building the column. Proof sketch: {name}`CatalogTable.Building.of_columns`, with the strict types, the declared types and the names taken from the layouts, and the alias column kept by {name}`AliasColumn.of_layout`.  -/
theorem CatalogTable.Building.of_layout {definition : Syntax.ColumnDefinition} {old new : CatalogTable}
    (building : old.Building definition)
    (columns : new.columns.map CatalogColumn.layout = old.columns.map CatalogColumn.layout)
    (primaryKey : new.primaryKey = old.primaryKey) (uniqueKeys : new.uniqueKeys = old.uniqueKeys)
    (alias : new.rowidAlias = old.rowidAlias) (ordinary : new.withoutRowid = old.withoutRowid) :
    new.Building definition := by
  refine building.of_columns (typing_eq_of_layout columns) ?_ (fun _ _ column => column.of_layout columns)
    primaryKey uniqueKeys alias ordinary
  have := congrArg (List.map fun (layout : Identifier × Option String × Option StrictType × Bool) =>
    layout.1.folded) columns
  simpa [List.map_map, Function.comp_def, CatalogColumn.layout] using this

/-- For every two lists of columns with the same layouts, the lists have the same names. Proof sketch: the name is a part of the layout.  -/
theorem names_eq_of_layout {old new : List CatalogColumn}
    (same : new.map CatalogColumn.layout = old.map CatalogColumn.layout) :
    new.map (·.name) = old.map (·.name) := by
  have := congrArg (List.map fun (layout : Identifier × Option String × Option StrictType × Bool) => layout.1) same
  simpa [List.map_map, Function.comp_def, CatalogColumn.layout] using this

/-- For every two lists of columns with the same names, the lists have the same folded names. Proof sketch: map the folding over the equal lists of names.  -/
theorem folded_eq_of_names {old new : List CatalogColumn} (same : new.map (·.name) = old.map (·.name)) :
    new.map (·.name.folded) = old.map (·.name.folded) := by
  have := congrArg (List.map Identifier.folded) same
  simpa [List.map_map, Function.comp_def] using this

/-- For every draft table and every second table with the same columns and the same rowid kind: if each position of the primary key of the second table is below the number of columns, each UNIQUE key of the second table is not empty and has only positions below the number of columns, and each rowid alias position of the second table has the primary key that is that position alone and is an alias column ({name}`AliasColumn`) of the columns, the second table is a draft. Proof sketch: the columns, and so the names and the strict ANY columns, are those of the first table.  -/
theorem CatalogTable.Draft.of_keys {old new : CatalogTable} (draft : old.Draft) (columns : new.columns = old.columns)
    (ordinary : new.withoutRowid = old.withoutRowid)
    (primaryKey : ∀ position ∈ new.primaryKey, position < old.columns.length)
    (uniqueKeys : ∀ key ∈ new.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < old.columns.length)
    (alias : ∀ position, new.rowidAlias = some position →
      new.primaryKey = [position] ∧ AliasColumn old.columns position) : new.Draft := by
  exact ⟨⟨by rw [columns]; exact primaryKey, by rw [columns]; exact uniqueKeys,
    by rw [columns]; exact draft.shaped.names, fun position found => by rw [columns]; exact alias position found⟩,
    ordinary.trans draft.ordinary, by rw [columns]; exact draft.declared⟩

end Belay.Sqlite.Model
