module

public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws
import Belay.Sqlite.Model.Resolution.Ddl.KeyLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws

public section

set_option doc.verso true

/-! The column constraints of CREATE TABLE keep the invariant of the table (ADR 0022, D3, slice 4):
a table that is {lit}`Building` a column is still building it after {lit}`applyConstraint`, and the
names of the columns and the strictness do not change. -/

namespace Belay.Sqlite.Model

/-- The table {lit}`new` is building the column that the definition describes, and has the names of
the columns and the strictness of the table {lit}`old`. -/
def CatalogTable.BuildStep (definition : Syntax.ColumnDefinition) (old new : CatalogTable) : Prop :=
  new.Building definition ∧ new.columns.map (·.name) = old.columns.map (·.name) ∧ new.strict = old.strict

/-- For every table that is building a column, there is a column that is the last element of the list of columns and the element at the position one below the number of columns, whose declared type is the reported type of the definition ({name}`reportedType`), and the list is not empty. Proof sketch: the building says that the declared type of the last element is the reported type.  -/
theorem CatalogTable.Building.last {definition : Syntax.ColumnDefinition} {table : CatalogTable}
    (building : table.Building definition) :
    ∃ column, table.columns.getLast? = some column ∧ table.columns[table.columns.length - 1]? = some column ∧
      column.declaredType = reportedType definition.declaredType ∧ 0 < table.columns.length := by
  have last := building.2
  cases found : table.columns.getLast? with
  | none => simp [found] at last
  | some column =>
    have indexed := found
    rw [List.getLast?_eq_getElem?] at indexed
    have inside := (List.getElem?_eq_some_iff.mp indexed).1
    refine ⟨column, rfl, ?_, ?_, by omega⟩
    · rw [← List.getLast?_eq_getElem?]; exact found
    rw [found] at last
    simpa using last

/-- For every table that is building a column and every change of a column that keeps the layout of each column, the table with {name}`updateLast` of its columns with the change is a step of the building ({name}`CatalogTable.BuildStep`). Proof sketch: {name}`updateLast` keeps the list of layouts ({name}`map_updateLast`), so {name}`CatalogTable.Building.of_layout` applies.  -/
theorem CatalogTable.BuildStep.of_updateLast {definition : Syntax.ColumnDefinition} {table : CatalogTable}
    (building : table.Building definition) (change : CatalogColumn → CatalogColumn)
    (keeps : ∀ column, (change column).layout = column.layout) :
    CatalogTable.BuildStep definition table { table with columns := updateLast table.columns change } := by
  have same : (updateLast table.columns change).map CatalogColumn.layout = table.columns.map CatalogColumn.layout :=
    map_updateLast _ _ _ keeps
  exact ⟨building.of_layout same rfl rfl rfl rfl, names_eq_of_layout same, rfl⟩

/-- For every table that is building a column and every change of the last column that keeps its
name, strict type and declared type: if the table has no rowid alias at the last column, the table
with the changed last column is a step of the building. Proof sketch: the alias column is not the last
column, so {name}`updateLast` keeps it ({name}`AliasColumn.updateLast`). -/
theorem CatalogTable.BuildStep.of_updateLast_unaliased {definition : Syntax.ColumnDefinition} {table : CatalogTable}
    (building : table.Building definition) (change : CatalogColumn → CatalogColumn)
    (keeps : ∀ column, (change column).name = column.name ∧ (change column).typing = column.typing)
    (unaliased : ∀ position, table.rowidAlias = some position → position + 1 < table.columns.length) :
    CatalogTable.BuildStep definition table { table with columns := updateLast table.columns change } := by
  have names : (updateLast table.columns change).map (·.name) = table.columns.map (·.name) :=
    map_updateLast _ _ _ fun column => (keeps column).1
  refine ⟨building.of_columns (new := { table with columns := updateLast table.columns change })
    (map_updateLast _ _ _ fun column => (keeps column).2) (folded_eq_of_names names) ?_ rfl rfl rfl rfl,
    names, rfl⟩
  exact fun position found alias => alias.updateLast change (unaliased position found)

/-- For every table that is building a column and every second table with the same columns, the same
strictness and the same rowid kind: assume three facts about the second table.
* Each position of its primary key is below the number of columns.
* Each of its UNIQUE keys is not empty and has only positions below the number of columns.
* Each of its rowid alias positions is its whole primary key and is an alias column of the columns.

Then the second table is a step of the building. It is building the column, it has the names of the
columns, and it has the strictness of the first table. Proof sketch: {name}`CatalogTable.Draft.of_keys`;
the last column is unchanged. -/
theorem CatalogTable.BuildStep.of_keys {definition : Syntax.ColumnDefinition} {old new : CatalogTable}
    (building : old.Building definition) (columns : new.columns = old.columns) (strict : new.strict = old.strict)
    (ordinary : new.withoutRowid = old.withoutRowid)
    (primaryKey : ∀ position ∈ new.primaryKey, position < old.columns.length)
    (uniqueKeys : ∀ key ∈ new.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < old.columns.length)
    (alias : ∀ position, new.rowidAlias = some position →
      new.primaryKey = [position] ∧ AliasColumn old.columns position) :
    CatalogTable.BuildStep definition old new :=
  ⟨⟨building.1.of_keys columns ordinary primaryKey uniqueKeys alias, by rw [columns]; exact building.2⟩,
    by rw [columns], strict⟩

/-- For every table that is building a column, direction, algorithm and allocation flag: if {name}`applyConstraint` of the PRIMARY KEY constraint of the column gives a table, the table is a step of the building ({name}`CatalogTable.BuildStep`). Proof sketch: the checks of the constraint leave a table without a primary key and a last column that is not generated; {name}`setPrimaryKey_cases` shows that the key is the last position, and that the alias, if any, is on a column that is not generated and whose declared type aliases the rowid ({name}`AliasColumn.of_aliasesRowid`).  -/
theorem applyConstraint_primaryKey {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {table result : CatalogTable} (building : table.Building definition) (descending : Bool)
    (algorithm : Option ConflictAlgorithm) (autoIncrement : Bool)
    (ok : applyConstraint tableName definition table (.primaryKey descending algorithm autoIncrement) = .ok result) :
    CatalogTable.BuildStep definition table result := by
  obtain ⟨column, getLast, indexed, declared, positive⟩ := building.last
  simp only [applyConstraint, getLast, Option.bind_some] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i empty generated
  obtain ⟨columns, strict, ordinary, primaryKey, alias, uniqueKeys⟩ := setPrimaryKey_cases ok
  have unbounded := building.1.shaped
  refine CatalogTable.BuildStep.of_keys building columns strict ordinary ?_ ?_ ?_
  · intro position member
    rw [primaryKey] at member
    simp only [List.mem_singleton] at member
    omega
  · exact fun key member => unbounded.uniqueKeys key (uniqueKeys key member)
  · intro position found
    rw [alias] at found
    split at found
    · rename_i aliases
      cases found
      refine ⟨primaryKey, AliasColumn.of_aliasesRowid indexed ?_ ?_ building.1.declared⟩
      · simpa using generated
      · simp only [Bool.and_eq_true] at aliases
        rw [declared]; exact aliases.1
    · cases found

/-- For every table that is building a column and every constraint of the column: if
{name}`applyConstraint` gives a table, the table is a step of the building. Proof sketch: the
constraints that change a column in place (DEFAULT, NOT NULL, COLLATE, REFERENCES) keep its layout; a
generated column changes only the generated flag, of a column that is not the rowid alias, because the
alias is the primary key, which the check refuses; the key constraints keep the columns. -/
theorem applyConstraint_step {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {table result : CatalogTable} (building : table.Building definition) (constraint : Syntax.ColumnConstraint)
    (ok : applyConstraint tableName definition table constraint = .ok result) :
    CatalogTable.BuildStep definition table result := by
  obtain ⟨column, getLast, indexed, declared, positive⟩ := building.last
  cases constraint with
  | primaryKey descending algorithm auto => exact applyConstraint_primaryKey building descending algorithm auto ok
  | check condition label text => cases ok; exact ⟨building, rfl, rfl⟩
  | unique algorithm =>
    obtain ⟨columns, strict, ordinary, primaryKey, alias, uniqueKeys⟩ := addUniqueKey_cases ok
    have shaped := building.1.shaped
    refine CatalogTable.BuildStep.of_keys building columns strict ordinary
      (fun position member => shaped.primaryKey position (by rw [← primaryKey]; exact member)) ?_ ?_
    · intro key member
      rcases uniqueKeys key member with old | new
      · exact shaped.uniqueKeys key old
      · subst new
        exact ⟨by simp, fun position member => by simp at member; omega⟩
    · intro position found
      rw [alias] at found
      obtain ⟨key, aliased⟩ := shaped.alias position found
      exact ⟨primaryKey.trans key, aliased⟩
  | default value text =>
    simp only [applyConstraint] at ok
    repeat' split at ok
    all_goals first | (cases ok; done) | (cases ok; exact .of_updateLast building _ fun _ => rfl)
  | notNull algorithm =>
    simp only [applyConstraint] at ok
    cases ok
    exact .of_updateLast building _ fun _ => rfl
  | collate name =>
    simp only [applyConstraint] at ok
    repeat' split at ok
    all_goals first | (cases ok; done) | (cases ok; exact .of_updateLast building _ fun _ => rfl)
  | references referenced columns onDelete onUpdate =>
    simp only [applyConstraint] at ok
    repeat' split at ok
    all_goals first | (cases ok; done) | (cases ok; exact .of_updateLast building _ fun _ => rfl)
  | deferral deferred =>
    simp only [applyConstraint] at ok
    cases ok
    obtain ⟨columns, primaryKey, uniqueKeys, alias, ordinary, strict⟩ := CatalogTable.deferLast_keeps table deferred
    exact ⟨building.of_layout columns primaryKey uniqueKeys alias ordinary, names_eq_of_layout columns, strict⟩
  | generated expression kind =>
    simp only [applyConstraint] at ok
    repeat' split at ok
    all_goals first | (cases ok; done) | skip
    rename_i _ _ notKey _
    cases ok
    refine .of_updateLast_unaliased building _ (fun _ => ⟨rfl, rfl⟩) fun position found => ?_
    obtain ⟨key, _⟩ := building.1.shaped.alias position found
    have inside := building.1.shaped.primaryKey position (by rw [key]; simp)
    rw [key] at notKey
    simp at notKey
    omega

/-! The table constraints of CREATE TABLE keep the invariant of the table (ADR 0022, D3, slice 4):
a draft stays a draft after {lit}`addTableConstraints`, and the names of the columns do not change. -/

/-- For every draft table and key positions that are below the number of columns and name no generated
column: if the table PRIMARY KEY makes the positions a rowid alias at a position, the key is that
position alone and its column is an alias column. Proof sketch: only a key of one position can be an
alias, and its column is not generated and has a declared type that aliases the rowid
({name}`AliasColumn.of_aliasesRowid`). -/
theorem tableKeyAlias {table : CatalogTable} (draft : table.Draft) {positions : List Nat} {alias : Nat}
    (found : (match positions with
      | [position] => if aliasesRowid (table.columns[position]?.bind fun x => x.declaredType) = true then some position
        else none
      | _ => none) = some alias)
    (below : ∀ position ∈ positions, position < table.columns.length)
    (noGenerated : ¬(positions.any fun position => (table.columns[position]?.bind fun x => x.generated).isSome) = true) :
    positions = [alias] ∧ AliasColumn table.columns alias := by
  rcases positions with _ | ⟨place, _ | ⟨other, tail⟩⟩ <;> try (simp at found; done)
  by_cases aliases : aliasesRowid (table.columns[place]?.bind fun x => x.declaredType) = true
  · simp only [aliases, ite_true, Option.some.injEq] at found
    subst found
    have inside := below place (by simp)
    obtain ⟨column, hcolumn⟩ : ∃ column, table.columns[place]? = some column :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    simp only [hcolumn, Option.bind_some, List.any_cons, List.any_nil, Bool.or_false] at aliases noGenerated
    refine ⟨rfl, AliasColumn.of_aliasesRowid hcolumn ?_ aliases draft.declared⟩
    simpa using noGenerated
  · simp [aliases] at found

/-- For every table name, draft table and list of table constraints: if {name}`addTableConstraints`
gives a table, the table is a draft with the names of the columns of the table. Proof sketch:
induction over the constraints; a key constraint names positions below the number of columns
({name}`keyPositions_cases`) and sets a rowid alias only for one column that is not generated and
whose declared type aliases the rowid ({name}`AliasColumn.of_aliasesRowid`); the other constraints
keep the columns, the keys and the alias, or keep the layouts of the columns. -/
theorem addTableConstraints_draft {tableName : Identifier} :
    ∀ {constraints : List Syntax.TableConstraint} {table result : CatalogTable}, table.Draft →
      addTableConstraints tableName table constraints = .ok result →
      result.Draft ∧ result.columns.map (·.name) = table.columns.map (·.name)
  | [], table, result, draft, ok => by cases ok; exact ⟨draft, rfl⟩
  | .check .. :: rest, table, result, draft, ok => addTableConstraints_draft draft (by simpa [addTableConstraints] using ok)
  | .primaryKey [] _ _ :: rest, table, result, draft, ok => by cases ok
  | .unique [] _ :: rest, table, result, draft, ok => by cases ok
  | .primaryKey (name :: names) algorithm _ :: rest, table, result, draft, ok => by
    rw [addTableConstraints] at ok
    rotate_left
    · simp
    split at ok
    · cases ok
    dsimp only at ok
    simp only [exceptBind_eq_ok] at ok
    obtain ⟨positions, found, ok⟩ := ok
    split at ok
    · cases ok
    rename_i _ noGenerated
    simp only [exceptBind_eq_ok] at ok
    obtain ⟨keyed, hset, hrest⟩ := ok
    obtain ⟨_, below⟩ := keyPositions_cases found
    obtain ⟨columns, strict, ordinary, primaryKey, alias, uniqueKeys⟩ := setPrimaryKey_cases hset
    have unbounded := draft.shaped
    have keyedDraft : keyed.Draft := by
      refine draft.of_keys columns ordinary ?_ ?_ ?_
      · intro position member; rw [primaryKey] at member; exact below position member
      · exact fun key member => unbounded.uniqueKeys key (uniqueKeys key member)
      · intro position found'
        rw [alias] at found'
        obtain ⟨key, aliased⟩ := tableKeyAlias draft found' below noGenerated
        exact ⟨primaryKey.trans key, columns ▸ aliased⟩
    obtain ⟨final, names⟩ := addTableConstraints_draft keyedDraft hrest
    exact ⟨final, names.trans (by rw [columns])⟩
  | .unique (name :: names) algorithm :: rest, table, result, draft, ok => by
    rw [addTableConstraints] at ok
    rotate_left
    · simp
    simp only [exceptBind_eq_ok] at ok
    obtain ⟨positions, found, keyed, hset, hrest⟩ := ok
    obtain ⟨lengths, below⟩ := keyPositions_cases found
    obtain ⟨columns, strict, ordinary, primaryKey, alias, uniqueKeys⟩ := addUniqueKey_cases hset
    have unbounded := draft.shaped
    have keyedDraft : keyed.Draft := by
      refine draft.of_keys columns ordinary ?_ ?_ ?_
      · intro position member; rw [primaryKey] at member; exact unbounded.primaryKey position member
      · intro key member
        rcases uniqueKeys key member with old | new
        · exact unbounded.uniqueKeys key old
        · subst new
          refine ⟨fun empty => ?_, below⟩
          subst empty
          simp at lengths
      · intro position found'
        rw [alias] at found'
        obtain ⟨key, aliased⟩ := unbounded.alias position found'
        exact ⟨primaryKey.trans key, aliased⟩
    obtain ⟨final, names⟩ := addTableConstraints_draft keyedDraft hrest
    exact ⟨final, names.trans (by rw [columns])⟩
  | .foreignKey columns target referenced onDelete onUpdate :: rest, table, result, draft, ok => by
    rw [addTableConstraints] at ok
    split at ok
    · cases ok
    dsimp only at ok
    simp only [exceptBind_eq_ok] at ok
    obtain ⟨positions, _, hrest⟩ := ok
    have same : ∀ new : CatalogTable, new.columns = table.columns → new.primaryKey = table.primaryKey →
        new.uniqueKeys = table.uniqueKeys → new.rowidAlias = table.rowidAlias →
        new.withoutRowid = table.withoutRowid → addTableConstraints tableName new rest = .ok result →
        result.Draft ∧ result.columns.map (·.name) = table.columns.map (·.name) := by
      intro new columns primaryKey uniqueKeys alias ordinary hnew
      obtain ⟨final, names⟩ := addTableConstraints_draft (draft.of_keys columns ordinary
        (fun position member => draft.shaped.primaryKey position (primaryKey ▸ member))
        (fun key member => draft.shaped.uniqueKeys key (uniqueKeys ▸ member))
        (fun position found => by
          rw [alias] at found
          obtain ⟨key, aliased⟩ := draft.shaped.alias position found
          exact ⟨primaryKey.trans key, aliased⟩)) hnew
      exact ⟨final, names.trans (by rw [columns])⟩
    exact same { table with foreignKeys := table.foreignKeys ++
      [{ table := target, columns := positions, referenced, onDelete, onUpdate }] } rfl rfl rfl rfl rfl hrest
  | .deferral deferred :: rest, table, result, draft, ok => by
    obtain ⟨columns, primaryKey, uniqueKeys, alias, ordinary, _⟩ := CatalogTable.deferLast_keeps table deferred
    have deferred : (table.deferLast deferred).Draft :=
      ⟨draft.shaped.of_layout columns primaryKey uniqueKeys alias, ordinary.trans draft.ordinary,
        draft.declared.of_typing (typing_eq_of_layout columns)⟩
    obtain ⟨final, names⟩ := addTableConstraints_draft deferred (by simpa [addTableConstraints] using ok)
    exact ⟨final, names.trans (names_eq_of_layout columns)⟩
termination_by constraints => constraints.length

end Belay.Sqlite.Model
