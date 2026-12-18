module

public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Query.Calm.RowChecks
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.RowChecks

public section

set_option doc.verso true

/-! A failure message cannot be mistaken for a successful integrity check. -/

namespace Belay.Sqlite.Model

/-- For every failure, its text is not the text {lit}`ok` ({name}`checkOk`), so the row
{lit}`ok` means that no check failed. Proof sketch: each text starts with a byte other than
{lit}`o`. -/
theorem CheckFailure.text_ne_ok (failure : CheckFailure) : failure.text ≠ checkOk := by
  cases failure <;> simp [CheckFailure.text, checkOk]

/-! A pragma produces no blocks exactly when every table yields no items. -/

/-- The positions that a check pragma scans. Proof sketch: split on the optional table. -/
theorem Database.checkPositions_eq (database : Database) (table : Option Nat) :
    database.checkPositions table = table.elim (List.range database.catalog.length) ([·]) := by
  cases table <;> rfl

/-- For every database, positions and items: no table at the positions gives items
({name}`Database.blocks` is empty) exactly when every table at the positions gives no items.
Proof sketch: a {lit}`filterMap` is empty when each position gives none, and a table gives none
exactly when it has no items. -/
theorem Database.blocks_eq_nil {α : Type} (database : Database) (positions : List Nat) (items : Nat → Table → List α) :
    database.blocks positions items = [] ↔
      ∀ position ∈ positions, ∀ table, database.table position = some table → items position table = [] := by
  unfold Database.blocks
  rw [List.filterMap_eq_nil_iff]
  refine forall_congr' fun position => imp_congr_right fun _ => ?_
  cases database.table position with
  | none => simp
  | some table =>
    simp only [Option.bind_some, forall_eq', Option.some.injEq]
    split <;> simp_all

/-- For every database, positions and items: each block of {name}`Database.blocks` has an item.
Proof sketch: a table that gives no items gives no block. -/
theorem Database.blocks_ne_nil {α : Type} {database : Database} {positions : List Nat} {items : Nat → Table → List α}
    {block : List α} (member : block ∈ database.blocks positions items) : block ≠ [] := by
  unfold Database.blocks at member
  obtain ⟨position, _, made⟩ := List.mem_filterMap.mp member
  cases present : database.table position with
  | none => simp [present] at made
  | some table =>
    simp only [present, Option.bind_some] at made
    revert made
    cases items position table with
    | nil => simp
    | cons item rest =>
      intro made
      cases made
      simp

/-- Each position contributes one block exactly when its table gives a nonempty list.
Proof sketch: expand the scan over positions. -/
theorem Database.blocks_eq {α : Type} (database : Database) (positions : List Nat)
    (items : Nat → Table → List α) :
    database.blocks positions items =
      positions.filterMap fun position => (database.table position).bind fun table =>
        match items position table with
        | [] => none
        | found => some found := by rfl

/-! The success row of a check pragma and the tables it checks. -/

/-- A table check starts with no earlier rows and checks the full scan.
Proof sketch: Unfold the table check to expose its initial state. -/
theorem Table.checkFailures_eq (quick : Bool) (name : Identifier) (indexes : List CheckedIndex) (table : Table) :
    table.checkFailures quick name indexes = table.failuresFrom quick name indexes [] table.scanRows := by rfl

/-- The catalog supplies the table name and the checked indexes at its position.
Proof sketch: Expand the database check into the catalog lookup and table check. -/
theorem Database.tableFailures_eq (database : Database) (quick : Bool) (position : Nat) (table : Table) :
    database.tableFailures quick position table =
      let name := (database.catalog[position]?.map (·.name)).getD default
      table.checkFailures quick name (database.catalog.checkedIndexes position name table.shape) := by rfl

/-- For every database, quick flag, limit and table choice: the check pragma gives the one row
{lit}`ok` ({name}`Database.checkRows`) exactly when no table at the positions of the choice
fails ({name}`Database.checkPositions`). Proof sketch: with one failing table, the rows are
texts of failures, and no failure has the text {lit}`ok` ({name}`CheckFailure.text_ne_ok`). -/
theorem Database.checkRows_ok_iff (database : Database) (quick : Bool) (limit : Nat) (table : Option Nat) :
    database.checkRows quick limit table = some [[.text checkOk]] ↔
      ∀ position ∈ database.checkPositions table, ∀ found, database.table position = some found →
        database.tableFailures quick position found = [] := by
  rw [← Database.blocks_eq_nil]
  unfold Database.checkRows
  cases database.blocks (database.checkPositions table) (database.tableFailures quick) with
  | nil => simp
  | cons failures rest =>
    cases rest with
    | nil =>
      simp only [Option.some.injEq, reduceCtorEq, iff_false]
      intro rows
      have member : [Value.text checkOk] ∈ (failures.take (checkLimit limit)).map fun failure => [Value.text failure.text] := by
        rw [rows]
        exact List.mem_singleton_self _
      obtain ⟨failure, _, text⟩ := List.mem_map.mp member
      exact failure.text_ne_ok (by simpa using text)
    | cons _ _ => simp

/-- The result is ok exactly when there are no failures for tables at the
requested position or, for a database check, all catalog positions.
Proof sketch: Use the successful row check criterion and split on the optional table. -/
theorem Database.checkPragma_ok_iff (database : Database) (quick : Bool) (limit : Nat) (table : Option Nat) :
    (Resolved.PragmaRows.check quick limit table).rowsOn database = some [[.text checkOk]] ↔
      ∀ position ∈ (match table with
        | some index => [index]
        | none => List.range database.catalog.length), ∀ found, database.table position = some found →
          database.tableFailures quick position found = [] := by
  show database.checkRows quick limit table = _ ↔ _
  rw [Database.checkRows_ok_iff]
  cases table <;> rfl

/-! The laws of {lit}`PRAGMA foreign_key_check` (ADR 0019, D2): the pragma gives no rows exactly
when the row-reference fact holds with catalog-selected mappings, or for the named table
when that table has the row-reference fact. This does not establish parent-schema compatibility. The laws are about the rows of the pragma: a
{lit}`foreign key mismatch` fails the statement at prepare before the rows
({lit}`Catalog.keyMismatch`). -/

/-- For every list and property of its items: the property holds for the first item of each
pair of {lit}`zipIdx` exactly when it holds for each item.
Proof sketch: each item has a pair at its index, and the first item of each pair is an item. -/
theorem forall_zipIdx_iff {α : Type} {items : List α} {property : α → Prop} :
    (∀ pair ∈ items.zipIdx, property pair.1) ↔ ∀ item ∈ items, property item := by
  constructor
  · intro all item member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    exact all (item, index) (List.mem_zipIdx_iff_getElem?.mpr found)
  · intro all pair member
    exact all pair.1 (List.fst_mem_of_mem_zipIdx member)

/-- For every database and table present at a position, the table gives no rows of
{lit}`PRAGMA foreign_key_check` ({name}`Database.keyCheckRows`) exactly when it satisfies
{name}`Table.RowReferencesHold` with catalog-selected mappings. Proof sketch: no row and key gives a row exactly when each row
satisfies each key, and the scan is a permutation of the rows
({name}`Table.scanRows_perm`). -/
theorem Database.keyCheckRows_eq_nil (database : Database) (position : Nat) (table : Table)
    (present : database.table position = some table) :
    database.keyCheckRows position table = [] ↔
      table.RowReferencesHold database.catalog.foreignKeyMapping database position := by
  rw [Table.rowReferencesHold_selected_iff database position table present]
  unfold Database.keyCheckRows
  simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff, table.scanRows_perm.mem_iff]
  have each : ∀ row, (∀ pair ∈ (childLinks database.catalog.foreignKeyLinks position).zipIdx,
      (if pair.1.satisfied database row then none else
        some (foreignKeyCheckRow ((database.catalog[position]?.map (·.name)).getD default) table.shape row pair.1
          pair.2)) = none) ↔
      ∀ link ∈ childLinks database.catalog.foreignKeyLinks position, link.satisfied database row = true := by
    intro row
    refine Iff.trans ?_ forall_zipIdx_iff
    refine forall_congr' fun pair => imp_congr_right fun _ => ?_
    cases pair.1.satisfied database row <;> simp
  simp only [each]
  exact ⟨fun all link found row member => all row member link found,
    fun all row member link found => all link found row member⟩

/-- For every database and table choice: {lit}`PRAGMA foreign_key_check` gives no rows
({name}`Database.foreignKeyCheckRows`) exactly when every table at the positions of the choice
({name}`Database.checkPositions`) satisfies {name}`Table.RowReferencesHold` with catalog-selected mappings.
Proof sketch: one table with rows gives its rows, which are not empty
({name}`Database.blocks_ne_nil`), and two or more give no result. -/
theorem Database.foreignKeyCheckRows_nil_iff (database : Database) (table : Option Nat) :
    database.foreignKeyCheckRows table = some [] ↔
      ∀ position ∈ database.checkPositions table, ∀ found, database.table position = some found →
        found.RowReferencesHold database.catalog.foreignKeyMapping database position := by
  have empty : database.foreignKeyCheckRows table = some [] ↔
      database.blocks (database.checkPositions table) database.keyCheckRows = [] := by
    unfold Database.foreignKeyCheckRows
    cases blocks : database.blocks (database.checkPositions table) database.keyCheckRows with
    | nil => simp
    | cons rows rest =>
      cases rest with
      | nil =>
        have member : rows ∈ database.blocks (database.checkPositions table) database.keyCheckRows := by
          rw [blocks]; exact List.mem_singleton_self rows
        simpa using Database.blocks_ne_nil member
      | cons _ _ => simp
  rw [empty, Database.blocks_eq_nil]
  exact forall_congr' fun position => imp_congr_right fun _ => forall_congr' fun found =>
    imp_congr_right fun present => database.keyCheckRows_eq_nil position found present

/-- For every database and table at a position: {lit}`PRAGMA foreign_key_check` of that table
({name}`Resolved.PragmaRows.rowsOn`) gives no rows exactly when the table satisfies
{name}`Table.RowReferencesHold` with catalog-selected mappings. The other tables need not satisfy their own foreign keys, but
the rows of the parent tables of the table decide both sides. -/
theorem Database.tableKeyCheck_nil_iff (database : Database) {position : Nat} {table : Table}
    (present : database.table position = some table) :
    (Resolved.PragmaRows.foreignKeyCheck (some position)).rowsOn database = some [] ↔
      table.RowReferencesHold database.catalog.foreignKeyMapping database position := by
  show database.foreignKeyCheckRows (some position) = _ ↔ _
  rw [Database.foreignKeyCheckRows_nil_iff]
  simp [Database.checkPositions, present]

/-- For every database: {lit}`PRAGMA foreign_key_check` of every table
({name}`Resolved.PragmaRows.rowsOn`) gives no rows exactly when the database satisfies
{name}`Database.RowReferencesHold` with catalog-selected mappings. Proof sketch: every table is at a position below the catalog
length ({name}`Database.table_lt`). -/
theorem Database.keyCheck_nil_iff (database : Database) :
    (Resolved.PragmaRows.foreignKeyCheck none).rowsOn database = some [] ↔
      database.RowReferencesHold database.catalog.foreignKeyMapping := by
  show database.foreignKeyCheckRows none = _ ↔ _
  rw [Database.foreignKeyCheckRows_nil_iff]
  rw [Database.RowReferencesHold_iff]
  simp only [Database.checkPositions, List.mem_range]
  exact ⟨fun all position found present => all position (Database.table_lt present) found present,
    fun all position _ found present => all position found present⟩

/-- A table with no child links contributes no foreign-key check rows.
Proof sketch: the scan has no links to report. -/
theorem Database.keyCheckRows_nil_of_noChildLinks (database : Database) (position : Nat) (table : Table)
    (noLinks : childLinks database.catalog.foreignKeyLinks position = []) :
    database.keyCheckRows position table = [] := by
  simp [Database.keyCheckRows, noLinks]

/-- A foreign-key check is modeled when its block list has at most one block.
Proof sketch: reduce the three cases of {name}`Database.foreignKeyCheckRows`. -/
theorem Database.foreignKeyCheckRows_some_of_blocks_bound (database : Database) (table : Option Nat)
    (bound : (database.blocks (database.checkPositions table) database.keyCheckRows).length ≤ 1) :
    ∃ rows, (Resolved.PragmaRows.foreignKeyCheck table).rowsOn database = some rows := by
  cases blocks : database.blocks (database.checkPositions table) database.keyCheckRows with
  | nil => exact ⟨[], by simp [Resolved.PragmaRows.rowsOn, Database.foreignKeyCheckRows, blocks]⟩
  | cons rows rest =>
    cases rest with
    | nil => exact ⟨rows, by simp [Resolved.PragmaRows.rowsOn, Database.foreignKeyCheckRows, blocks]⟩
    | cons next tail =>
      have contradiction : False := by
        rw [blocks] at bound
        simp at bound
      exact contradiction.elim

end Belay.Sqlite.Model
