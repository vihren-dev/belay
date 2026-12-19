module

public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
public import Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws

public section

set_option doc.verso true

/-! The small facts about the steps of CREATE TABLE that {lit}`ColumnDefinitionShapeLaws` combines
(ADR 0022, D3, slice 4): what the key steps ({lit}`setPrimaryKey`, {lit}`addUniqueKey`,
{lit}`keyPositions`) and the steps that change the columns ({lit}`CatalogTable.deferLast`) leave
unchanged. -/

namespace Belay.Sqlite.Model

/-- For every fold over a list that can fail, property, and step that keeps the property: if the
property holds for the start value and the fold gives a value, the property holds for the value.
Proof sketch: induction over the list. -/
theorem foldlM_except_invariant {ε α β : Type} (step : β → α → Except ε β) (property : β → Prop)
    (keeps : ∀ before item after, property before → step before item = .ok after → property after) :
    ∀ (items : List α) (start final : β), property start → items.foldlM step start = .ok final → property final
  | [], start, final, h, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok; subst ok; exact h
  | item :: rest, start, final, h, ok => by
    simp only [List.foldlM_cons, exceptBind_eq_ok] at ok
    obtain ⟨next, hnext, hrest⟩ := ok
    exact foldlM_except_invariant step property keeps rest next final (keeps _ _ _ h hnext) hrest

/-- For every table, positions, alias, direction, algorithm and allocation flag: if {name}`setPrimaryKey` gives a
table, the table has the columns, the strictness and the rowid kind of the old table, the positions
as primary key, the alias, and no UNIQUE key that the old table did not have. Proof sketch: both
cases of {name}`setPrimaryKey` update only keys. -/
theorem setPrimaryKey_cases {table result : CatalogTable} {positions : List Nat} {alias : Option Nat}
    {descending autoIncrement : Bool} {algorithm : Option ConflictAlgorithm}
    (ok : setPrimaryKey table positions alias descending algorithm autoIncrement = .ok result) :
    result.columns = table.columns ∧ result.strict = table.strict ∧ result.withoutRowid = table.withoutRowid ∧
      result.primaryKey = positions ∧ result.rowidAlias = alias ∧ ∀ key ∈ result.uniqueKeys, key ∈ table.uniqueKeys := by
  unfold setPrimaryKey at ok
  rcases alias with _ | place
  · cases hfind : table.uniqueKeys.idxOf? positions with
    | none =>
      simp only [hfind] at ok
      cases ok
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ member => member⟩
    | some index =>
      simp only [hfind, exceptBind_eq_ok] at ok
      obtain ⟨_, _, same⟩ := ok
      cases same
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun key member => List.mem_of_mem_eraseIdx member⟩
  · cases hfind : table.uniqueKeys.idxOf? positions <;> (simp only at ok; cases ok)
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ member => member⟩

/-- For every table, positions and algorithm: if {name}`addUniqueKey` gives a table, the table has the
columns, the strictness, the rowid kind, the primary key and the alias of the old table, and each of
its UNIQUE keys is a UNIQUE key of the old table or the new positions. Proof sketch: a key that is
already there changes only an algorithm, and a new key is appended. -/
theorem addUniqueKey_cases {table result : CatalogTable} {positions : List Nat} {algorithm : Option ConflictAlgorithm}
    (ok : addUniqueKey table positions algorithm = .ok result) :
    result.columns = table.columns ∧ result.strict = table.strict ∧ result.withoutRowid = table.withoutRowid ∧
      result.primaryKey = table.primaryKey ∧ result.rowidAlias = table.rowidAlias ∧
      ∀ key ∈ result.uniqueKeys, key ∈ table.uniqueKeys ∨ key = positions := by
  unfold addUniqueKey at ok
  split at ok
  · simp only [exceptBind_eq_ok] at ok
    obtain ⟨_, _, same⟩ := ok
    cases same
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ member => .inl member⟩
  · split at ok
    · simp only [exceptBind_eq_ok] at ok
      obtain ⟨_, _, same⟩ := ok
      cases same
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ member => .inl member⟩
    · cases ok
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun key member => ?_⟩
      rcases List.mem_append.mp member with old | new
      · exact .inl old
      · exact .inr (List.mem_singleton.mp new)

/-- For every table and deferral, {name}`CatalogTable.deferLast` keeps the layouts of the columns, the
keys, the alias, the strictness and the rowid kind. Proof sketch: it changes the foreign keys of the
table or of one column. -/
theorem CatalogTable.deferLast_keeps (table : CatalogTable) (deferred : Bool) :
    (table.deferLast deferred).columns.map CatalogColumn.layout = table.columns.map CatalogColumn.layout ∧
      (table.deferLast deferred).primaryKey = table.primaryKey ∧
      (table.deferLast deferred).uniqueKeys = table.uniqueKeys ∧ (table.deferLast deferred).rowidAlias = table.rowidAlias ∧
      (table.deferLast deferred).withoutRowid = table.withoutRowid ∧ (table.deferLast deferred).strict = table.strict := by
  exact table.deferLast_preserves deferred CatalogColumn.layout (fun _ _ => rfl)

/-! Resolved keys have one position per name and stay within the column list. -/

/-- For every columns, names and positions: if {name}`keyPositions` gives positions, there is one
position for each name, and each is below the number of columns. Proof sketch: induction over the
names; a found column is below the length ({name}`columnPosition_lt`). -/
theorem keyPositions_cases {columns : List CatalogColumn} :
    ∀ {names : List Identifier} {positions : List Nat}, keyPositions columns names = .ok positions →
      positions.length = names.length ∧ ∀ position ∈ positions, position < columns.length
  | [], positions, ok => by
    simp only [keyPositions, Except.ok.injEq] at ok; subst ok; simp
  | name :: rest, positions, ok => by
    simp only [keyPositions] at ok
    cases found : columnPosition columns name with
    | none => simp [found] at ok
    | some position =>
      simp only [found] at ok
      cases hrest : keyPositions columns rest with
      | error _ => simp [hrest, Except.map] at ok
      | ok tail =>
        simp only [hrest, Except.map, Except.ok.injEq] at ok
        subst ok
        obtain ⟨lengths, below⟩ := keyPositions_cases hrest
        refine ⟨by simp [lengths], fun place member => ?_⟩
        rcases List.mem_cons.mp member with rfl | inner
        · exact columnPosition_lt found
        · exact below place inner

/-! Membership in the constraint keys that SQLite assigns indexes to. -/

/-- An indexed primary key has at least one column, by the first test
in the indexing decision. -/
theorem CatalogTable.primaryIndexed_nonempty {table : CatalogTable}
    (indexed : table.primaryIndexed = true) : table.primaryKey.isEmpty = false := by
  simp [primaryIndexed] at indexed
  simpa using indexed.1

/-- For every table and entry of {name}`CatalogTable.constraintKeys`: the entry is a UNIQUE key
of the table that is not marked as the primary key, or the primary key, marked as such, when it
has an index ({name}`CatalogTable.primaryIndexed`).
Proof sketch: the entry is in the UNIQUE keys before or after the primary key, which {lit}`take` and
{lit}`drop` keep, or it is the primary key. -/
theorem CatalogTable.of_mem_constraintKeys {table : CatalogTable} {entry : List Nat × Bool × Bool}
    (member : entry ∈ table.constraintKeys) :
    (entry.2.2 = false ∧ entry.1 ∈ table.uniqueKeys) ∨
      (entry.2.2 = true ∧ entry.1 = table.primaryKey ∧ table.primaryIndexed = true) := by
  have ofUnique : ∀ entry ∈ table.uniqueKeys.zipIdx.map (fun (positions, index) =>
      (positions, table.uniqueAlgorithm index == some ConflictAlgorithm.replace, false)), entry.2.2 = false ∧ entry.1 ∈ table.uniqueKeys := by
    intro entry found
    obtain ⟨⟨positions, index⟩, inZip, rfl⟩ := List.mem_map.mp found
    exact ⟨rfl, List.fst_mem_of_mem_zipIdx inZip⟩
  unfold CatalogTable.constraintKeys at member
  split at member
  · rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with taken | primary
      · exact .inl (ofUnique entry (List.mem_of_mem_take taken))
      · simp only [List.mem_singleton] at primary
        subst primary
        exact .inr ⟨rfl, rfl, by assumption⟩
    · exact .inl (ofUnique entry (List.mem_of_mem_drop back))
  · exact .inl (ofUnique entry member)

/-- For every table and UNIQUE key of it: {name}`CatalogTable.constraintKeys` has the key, not
marked as the primary key.
Proof sketch: the key has an index in the list, so its entry is in the mapped {lit}`zipIdx`, which
the split by {lit}`take` and {lit}`drop` keeps. -/
theorem CatalogTable.mem_constraintKeys_of_unique {table : CatalogTable} {positions : List Nat}
    (member : positions ∈ table.uniqueKeys) : ∃ replace, (positions, replace, false) ∈ table.constraintKeys := by
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  have inZip : (positions, index) ∈ table.uniqueKeys.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
  have inUniques := List.mem_map_of_mem (f := fun ((positions, index) : List Nat × Nat) =>
    (positions, table.uniqueAlgorithm index == some ConflictAlgorithm.replace, false)) inZip
  refine ⟨table.uniqueAlgorithm index == some ConflictAlgorithm.replace, ?_⟩
  unfold CatalogTable.constraintKeys
  split
  · rw [← List.take_append_drop table.uniqueBeforePrimary (List.map _ _)] at inUniques
    simp only [List.mem_append] at inUniques ⊢
    rcases inUniques with taken | dropped
    · exact .inl (.inl taken)
    · exact .inr dropped
  · exact inUniques

/-- For every table with an index of its primary key ({name}`CatalogTable.primaryIndexed`):
{name}`CatalogTable.constraintKeys` has the primary key, marked as such.
Proof sketch: the definition inserts the primary key when it has an index. -/
theorem CatalogTable.mem_constraintKeys_of_primary {table : CatalogTable} (indexed : table.primaryIndexed = true) :
    ∃ replace, (table.primaryKey, replace, true) ∈ table.constraintKeys := by
  refine ⟨table.primaryKeyAlgorithm == some ConflictAlgorithm.replace, ?_⟩
  unfold CatalogTable.constraintKeys
  simp [indexed]

/-- For every table whose primary key is not empty and has no index
({name}`CatalogTable.primaryIndexed`): the primary key is the rowid alias alone.
Proof sketch: {name}`CatalogTable.primaryIndexed` is false for a key that is not empty only when it
is the alias. -/
theorem CatalogTable.alias_of_not_indexed {table : CatalogTable} (nonempty : table.primaryKey ≠ [])
    (unindexed : table.primaryIndexed = false) : ∃ position, table.rowidAlias = some position ∧ table.primaryKey = [position] := by
  unfold CatalogTable.primaryIndexed at unindexed
  cases alias : table.rowidAlias with
  | none => cases primary : table.primaryKey <;> simp_all
  | some position => exact ⟨position, rfl, by cases primary : table.primaryKey <;> simp_all⟩

end Belay.Sqlite.Model
