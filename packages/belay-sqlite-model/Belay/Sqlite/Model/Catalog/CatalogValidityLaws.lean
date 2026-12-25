module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! The names of a supported catalog (ADR 0022, D3): {lit}`Catalog.supported` holds exactly when the folded
names are unique and every object is supported. The laws are below the resolver of a rename, which proves that
the catalog after it keeps unique names from the test of {lit}`Catalog.supported` that it ends with. -/

namespace Belay.Sqlite.Model

/-- For every list: the list that {lit}`List.eraseDups` gives is not
longer than the list, and it has the length of the list exactly when the list has no duplicate.
Proof sketch: strong induction on the length. The head stays; the tail loses the elements equal to
the head, which leaves a list that is shorter than the tail, or equal to it exactly when the head
is not in the tail. -/
theorem length_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (size : Nat) (items : List α), items.length = size →
      items.eraseDups.length ≤ items.length ∧ (items.eraseDups.length = items.length ↔ items.Nodup) := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro items hsize
    cases items with
    | nil => simp
    | cons head tail =>
      have smaller : (tail.filter fun item => !item == head).length < size := by
        have := List.length_filter_le (fun item => !item == head) tail
        simp only [List.length_cons] at hsize
        omega
      obtain ⟨le, iff⟩ := ih _ smaller _ rfl
      have bound := List.length_filter_le (fun item => !item == head) tail
      rw [List.eraseDups_cons]
      simp only [List.length_cons]
      refine ⟨by omega, ?_⟩
      constructor
      · intro equal
        have whole : (tail.filter fun item => !item == head).length = tail.length := by omega
        have all := List.length_filter_eq_length_iff.mp whole
        have same : (tail.filter fun item => !item == head) = tail := List.filter_eq_self.mpr all
        have free : tail.Nodup := by
          have := iff.mp (by omega)
          rwa [same] at this
        refine List.nodup_cons.mpr ⟨fun inside => ?_, free⟩
        have := all head inside
        simp at this
      · intro nodup
        obtain ⟨absent, free⟩ := List.nodup_cons.mp nodup
        have same : (tail.filter fun item => !item == head) = tail :=
          List.filter_eq_self.mpr fun item inside => by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
            exact fun equal => absent (equal ▸ inside)
        have equal := iff.mpr (by rwa [same])
        have lengths : (tail.filter fun item => !item == head).length = tail.length := by rw [same]
        omega

/-- For every catalog, the number of folded names is the number of tables, views and indexes. Proof sketch:
{lit}`List.map` keeps the length. -/
theorem Catalog.length_foldedNames (catalog : Catalog) :
    catalog.foldedNames.length = (catalog.filter (!·.isTrigger)).length := by
  simp [Catalog.foldedNames]

/-- For every limits and catalog, {name}`Catalog.supported` holds exactly when the folded names of
the catalog are unique ({name}`Catalog.NamesUnique`) and every object is supported under the
catalog ({name}`CatalogObject.supported`). Proof sketch: the number of names without duplicates
equals the number of names exactly when there is no duplicate ({name}`length_eraseDups_iff`). -/
theorem Catalog.supported_iff (limits : Limits) (catalog : Catalog) :
    catalog.supported limits = true ↔
      catalog.NamesUnique ∧ ∀ object ∈ catalog, object.supported limits catalog = true := by
  unfold Catalog.supported Catalog.NamesUnique
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  rw [← Catalog.length_foldedNames]
  exact and_congr_left' (length_eraseDups_iff _ _ rfl).2

/-! Laws of {lit}`Catalog.Valid` that the resolver facts of slice 4 use (ADR 0022, D3): the
validity of a catalog as a statement about its names and its objects, and the validity of a
catalog with one object appended. -/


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
    by_cases temp : trigger.temporary
    · simp [temp]
    simp only [temp, Bool.false_or] at supported ⊢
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

/-- A trigger with an ordinary name preserves validity if temporary or on a known table.
Temporary bindings live on the connection.
Proof sketch: Apply the catalog append rule. The existing target lookup still succeeds after the append. -/
theorem Catalog.Valid.appendTrigger {limits : Limits} {catalog : Catalog} {name : Identifier}
    {trigger : CatalogTrigger} (valid : catalog.Valid limits) (notReserved : reservedName name = false)
    (found : trigger.temporary = true ∨ (catalog.findTable trigger.table).isSome = true) :
    (catalog.createTrigger name trigger).Valid limits := by
  refine valid.append _ (fun isTrigger => absurd isTrigger (by simp [CatalogObject.isTrigger,
    CatalogEntry.isTrigger])) ?_
  rcases found with temp | found
  · simp [CatalogObject.supported, notReserved, temp]
  obtain ⟨pair, present⟩ := Option.isSome_iff_exists.mp found
  simp [CatalogObject.supported, notReserved, Catalog.findTable_append_of_some
    [{ name, entry := .trigger trigger }] present]

/-! {lit}`CatalogTable.supported` as a list of facts (ADR 0022, D3, slice 4). The check is a
conjunction of Boolean tests; the resolver facts prove and use the facts one by one. -/


/-- The facts that {name}`CatalogTable.supported` checks, for the given limits and table:
* the table has a column, and at most as many as the limits allow;
* no two columns have the same folded name, and no column has a name of the rowid;
* each position of the primary key is below the number of columns;
* each key of {name}`CatalogTable.uniqueKeys` is not empty and has only positions below the number of columns;
* a rowid alias at a position is the whole primary key, in a table that is not WITHOUT ROWID, and its
  column is not generated and has INTEGER affinity;
* each CHECK constraint reads only columns below the number of columns. -/
def CatalogTable.SupportedFacts (limits : Limits) (table : CatalogTable) : Prop :=
  table.columns ≠ [] ∧ table.columns.length ≤ limits.columns ∧
    (table.columns.map (·.name.folded)).Nodup ∧ (∀ column ∈ table.columns, rowidName column.name = false) ∧
    (∀ position ∈ table.primaryKey, position < table.columns.length) ∧
    (∀ key ∈ table.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < table.columns.length) ∧
    (∀ position, table.rowidAlias = some position → table.primaryKey = [position] ∧ table.withoutRowid = false ∧
      ∃ column, table.columns[position]? = some column ∧ column.generated = none ∧ column.affinity = .integer) ∧
    (∀ check ∈ table.allChecks, check.condition.readsBelow table.columns.length = true)

/-- For every table and limits, {name}`CatalogTable.supported` holds exactly when the table has the
facts of {name}`CatalogTable.SupportedFacts`. Proof sketch: unfold the Boolean tests into their
propositions; the names without duplicates are unique exactly when the folded names are
({name}`length_eraseDups_iff`). -/
theorem CatalogTable.supported_iff (limits : Limits) (table : CatalogTable) :
    table.supported limits = true ↔ table.SupportedFacts limits := by
  have names := (length_eraseDups_iff _ (table.columns.map (·.name.folded)) rfl).2
  simp only [List.length_map] at names
  have alias : table.aliasSupported = true ↔ ∀ position, table.rowidAlias = some position →
      table.primaryKey = [position] ∧ table.withoutRowid = false ∧
        ∃ column, table.columns[position]? = some column ∧ column.generated = none ∧
          column.affinity = .integer := by
    unfold CatalogTable.aliasSupported
    cases hrow : table.rowidAlias with
    | none => simp
    | some position =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.any_eq_true, Option.some.injEq,
        forall_eq', Option.isNone_iff_eq_none, beq_iff_eq]
      constructor
      · rintro ⟨⟨key, off⟩, column, found, none, integer⟩
        exact ⟨key, off, column, found, none, integer⟩
      · rintro ⟨key, off, column, found, none, integer⟩
        exact ⟨⟨key, off⟩, column, found, none, integer⟩
  unfold CatalogTable.supported CatalogTable.checksReadBelow supportedKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff,
    List.all_eq_true, Bool.or_eq_true, ne_eq, names, alias, CatalogTable.SupportedFacts]
  have primary : (table.primaryKey = [] ∨ table.primaryKey.isEmpty = false ∧
      ∀ position ∈ table.primaryKey, position < table.columns.length) ↔
      ∀ position ∈ table.primaryKey, position < table.columns.length := by
    cases table.primaryKey <;> simp
  have rowid : (table.columns.any fun column => rowidName column.name) = false ↔
      ∀ column ∈ table.columns, rowidName column.name = false := by simp
  rw [primary, rowid]
  simp only [and_assoc]
  simp

/-- For every supported table with a rowid alias, the alias belongs to its primary key.
Proof sketch: {name}`CatalogTable.supported_iff` gives that singleton primary key. -/
theorem CatalogTable.alias_primaryKey {shape : CatalogTable} {limits : Limits}
    (supported : shape.supported limits = true) {alias : Nat} (found : shape.rowidAlias = some alias) :
    alias ∈ shape.primaryKey := by
  have facts := (shape.supported_iff limits).mp supported
  have key := (facts.2.2.2.2.2.2.1 alias found).1
  simp [key]

/-- For every limits, database with a valid catalog, target and table at the target: the column of the
rowid alias of the table, if there is one, is not generated. Proof sketch: a supported table has that fact
({name}`CatalogTable.SupportedFacts`). -/
theorem Database.aliasUngenerated {limits : Limits} {database : Database} (valid : database.catalog.Valid limits)
    {target : Nat} {table : Table} (found : database.table target = some table) :
    ∀ position, table.shape.rowidAlias = some position →
      ∃ column, table.shape.columns[position]? = some column ∧ column.generated = none := by
  obtain ⟨_, _, _, _, _, _, alias, _⟩ := (CatalogTable.supported_iff _ _).mp
    (valid.tableSupported (Database.tableAt_of_table found))
  intro position same
  obtain ⟨_, _, column, atColumn, ungenerated, _⟩ := alias position same
  exact ⟨column, atColumn, ungenerated⟩

/-- A supported rowid alias names a column with integer affinity.
Proof sketch: take the column witness from the alias clause of the support facts. -/
theorem CatalogTable.alias_integer {shape : CatalogTable} {limits : Limits}
    (supported : shape.supported limits = true) {position : Nat} (found : shape.rowidAlias = some position) :
    ∃ column, shape.columns[position]? = some column ∧ column.affinity = .integer := by
  have facts := (shape.supported_iff limits).mp supported
  obtain ⟨_, _, column, atColumn, _, affinity⟩ := facts.2.2.2.2.2.2.1 position found
  exact ⟨column, atColumn, affinity⟩

/-- The individual checks that establish support for a newly resolved table.
Expand the facts from {name}`CatalogTable.supported_iff`. -/
theorem CatalogTable.supported_iff_fields (limits : Limits) (table : CatalogTable) :
    table.supported limits = true ↔
      table.columns ≠ [] ∧ table.columns.length ≤ limits.columns ∧
        (table.columns.map (·.name.folded)).Nodup ∧ (∀ column ∈ table.columns, rowidName column.name = false) ∧
        (∀ position ∈ table.primaryKey, position < table.columns.length) ∧
        (∀ key ∈ table.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < table.columns.length) ∧
        (∀ position, table.rowidAlias = some position → table.primaryKey = [position] ∧ table.withoutRowid = false ∧
          ∃ column, table.columns[position]? = some column ∧ column.generated = none ∧ column.affinity = .integer) ∧
        (∀ check ∈ table.allChecks, check.condition.readsBelow table.columns.length = true) :=
  table.supported_iff limits

/-- Recording spelling and inline UNIQUE positions preserves every support test.
Neither field occurs in the definition of support. -/
theorem CatalogTable.supported_spelling (limits : Limits) (table : CatalogTable)
    (inlineUnique : List Nat) (exactNames : Bool) :
    ({ table with inlineUnique, exactNames } : CatalogTable).supported limits = table.supported limits := by rfl

/-- A fresh, ordinary table name, a supported table and a valid allocation flag satisfy the catalog append rule.
Proof sketch: Use the catalog append rule. The ordinary name leaves only the supplied table support test. -/
theorem Catalog.Valid.appendTable {limits : Limits} {catalog : Catalog} {name : Identifier} {table : CatalogTable}
    (valid : catalog.Valid limits) (fresh : catalog.find name = none) (ordinary : reservedName name = false)
    (supported : table.supported limits = true) (auto : table.autoKeySupported = true) : (catalog.createTable name table).Valid limits := by
  refine valid.append { name, entry := .table table } (fun _ => fresh) ?_
  simp only [CatalogObject.supported, ordinary, auto, Bool.not_false, Bool.true_or, Bool.and_true]
  exact supported

/-! The validity of a catalog after ALTER TABLE ADD COLUMN (ADR 0022, D3, slice 4): the table
gets one more column, so every key and every CHECK of the table, and every index on it, still
reads only columns below the width. -/


open Resolved

/-- For every index, width and larger width: an index that is supported for the width
({name}`CatalogIndex.supported`) is supported for the larger width. Proof sketch: each test of
{name}`CatalogIndex.supported` is a bound on positions or on the columns that an expression reads,
and a bound on the width stays true for a larger width. -/
theorem CatalogIndex.supported_mono {index : CatalogIndex} {width other : Nat}
    (supported : index.supported width = true) (le : width ≤ other) : index.supported other = true := by
  simp only [CatalogIndex.supported, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Option.all_eq_true] at supported ⊢
  obtain ⟨⟨⟨nonempty, positions⟩, terms⟩, filter⟩ := supported
  refine ⟨⟨⟨nonempty, fun position member => Nat.lt_of_lt_of_le (positions position member) le⟩, ?_⟩, ?_⟩
  · intro key member
    have := terms key member
    cases hterm : key.term with
    | column _ => simp
    | expression value =>
      rw [hterm] at this
      exact Expr.readsBelow_mono le this
  · intro condition member
    exact Expr.readsBelow_mono le (filter condition member)

/-- For every table, column and limits: if the table is supported, the column fits under the column
limit, its name is new and not a name of the rowid, and its CHECK constraints read only columns below
the new width, then the table with the column appended is supported. Proof sketch: the facts of
{name}`CatalogTable.SupportedFacts` of the old table stay true for the longer column list, and the
new column adds one fact of each kind. -/
theorem CatalogTable.supported_addColumn {limits : Limits} {table : CatalogTable} {column : CatalogColumn}
    (supported : table.supported limits = true) (fits : table.columns.length + 1 ≤ limits.columns)
    (fresh : (columnPosition table.columns column.name).isNone = true) (ordinary : rowidName column.name = false)
    (checks : ∀ check ∈ column.checks, check.condition.readsBelow (table.columns.length + 1) = true) :
    ({ table with columns := table.columns ++ [column] } : CatalogTable).supported limits = true := by
  rw [CatalogTable.supported_iff] at supported ⊢
  obtain ⟨_, _, names, rowid, primary, unique, alias, old⟩ := supported
  have grows : ∀ position, position < table.columns.length → position < table.columns.length + 1 := by omega
  refine ⟨by simp, by simpa using fits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨names, by simp, ?_⟩
    intro name inside other single same
    simp only [List.mem_singleton] at single
    subst single
    obtain ⟨found, member, rfl⟩ := List.mem_map.mp inside
    have none := (findPosition_eq_none_iff _ _).mp (Option.map_eq_none_iff.mp (Option.isNone_iff_eq_none.mp fresh))
    have := none found member
    simp [Identifier.sameName_eq, same] at this
  · intro found member
    rcases List.mem_append.mp member with old | new
    · exact rowid found old
    · simp only [List.mem_singleton] at new; subst new; exact ordinary
  · intro position member
    simpa using grows position (primary position member)
  · intro key member
    exact ⟨(unique key member).1, fun position inside => by simpa using grows position ((unique key member).2 position inside)⟩
  · intro position hposition
    obtain ⟨key, off, existing, found, generated, integer⟩ := alias position hposition
    refine ⟨key, off, existing, ?_, generated, integer⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
    exact found
  · intro check member
    simp only [CatalogTable.allChecks, List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at member
    simp only [List.length_append, List.length_singleton]
    rcases member with (older | newer) | table
    · exact Expr.readsBelow_mono (Nat.le_succ _) (old check (by simp [CatalogTable.allChecks, older]))
    · exact checks check newer
    · exact Expr.readsBelow_mono (Nat.le_succ _) (old check (by simp [CatalogTable.allChecks, table]))

/-- The AUTO key test ignores the spelling and inline UNIQUE positions of a table.
Proof sketch: the test only reads the alias, allocation flag and column types. -/
theorem CatalogTable.autoKeySupported_spelling (table : CatalogTable) (inlineUnique : List Nat) (exactNames : Bool) :
    ({ table with inlineUnique, exactNames } : CatalogTable).autoKeySupported = table.autoKeySupported := by rfl

/-- A fresh, ordinary table with valid allocation and support checks preserves validity
when the sequence table passes the support check for AUTOINCREMENT. Proof sketch: append the
user table, then apply the append rule again if SQLite creates its sequence table. -/
theorem Catalog.Valid.appendTableWithSequence {limits : Limits} {catalog : Catalog} {name : Identifier} {table : CatalogTable}
    (valid : catalog.Valid limits) (fresh : catalog.find name = none) (ordinary : reservedName name = false)
    (supported : table.supported limits = true) (auto : table.autoKeySupported = true)
    (room : ¬(table.autoIncrement && !Catalog.sequenceTable.supported limits) = true) :
    (catalog.createTableWithSequence name table).Valid limits := by
  have user := valid.appendTable fresh ordinary supported auto
  simp only [Catalog.createTableWithSequence]
  split
  · rename_i needs
    obtain ⟨enabled, absent⟩ := Bool.and_eq_true_iff.mp needs
    have shape : Catalog.sequenceTable.supported limits = true := by
      change table.autoIncrement = true at enabled
      simpa [enabled] using room
    refine user.append { name := Catalog.sequenceName, entry := .table Catalog.sequenceTable }
      (fun _ => Option.isNone_iff_eq_none.mp absent) ?_
    simp [CatalogObject.supported, shape, show Catalog.sequenceTable.autoKeySupported = true from rfl]
  · exact user

end Belay.Sqlite.Model
