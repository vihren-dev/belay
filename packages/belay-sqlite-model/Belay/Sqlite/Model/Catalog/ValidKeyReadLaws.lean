module

public import Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.CatalogValidLaws
import all Belay.Sqlite.Model.Catalog.KeyReadLaws
import all Belay.Sqlite.Model.Catalog.TableSupportLaws
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.DatabaseKeys
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.Keys

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every index and width: if {name}`CatalogIndex.supported` holds for the width, the unique key of
the index ({name}`CatalogIndex.uniqueKey`) reads only columns below the width
({name}`UniqueKey.readsBelow`). Proof sketch: the key has the terms and the filter of the index, and
the definition of support gives the same bounds as the definition of the reading. -/
theorem CatalogIndex.uniqueKey_readsBelow {index : CatalogIndex} {width : Nat}
    (supported : index.supported width = true) : index.uniqueKey.readsBelow width = true := by
  simp only [CatalogIndex.supported, Bool.and_eq_true, List.all_eq_true, List.mem_filterMap,
    decide_eq_true_eq, forall_exists_index, and_imp] at supported
  obtain ⟨⟨⟨_, positions⟩, terms⟩, filter⟩ := supported
  simp only [CatalogIndex.uniqueKey, UniqueKey.readsBelow, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun key member => ?_, filter⟩
  cases hterm : key.term with
  | column position => exact decide_eq_true (positions position key member (by rw [hterm]))
  | expression value => simpa [KeyTerm.readsBelow, hterm] using terms key member

/-- For every valid catalog, position and table at the position: each unique key of the position for
the table reads only columns below the width of the table ({name}`UniqueKey.readsBelow`). Proof sketch: a
key of the primary key or of a UNIQUE constraint names columns below the width, because the table is
supported; a key of a unique index is the key of an index that is supported for this table
({name}`CatalogIndex.uniqueKey_readsBelow`). -/
theorem Catalog.Valid.uniqueKeys_readsBelow {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {position : Nat} {shape : CatalogTable} (present : catalog.tableAt position = some shape) :
    ∀ key ∈ catalog.uniqueKeys position shape, key.readsBelow shape.columns.length = true := by
  obtain ⟨_, _, _, _, primary, unique, _⟩ := (CatalogTable.supported_iff _ _).mp (valid.tableSupported present)
  intro key member
  unfold Catalog.uniqueKeys at member
  rcases List.mem_append.mp member with tableKey | indexKey
  · obtain ⟨positions, inside, rfl⟩ := List.mem_map.mp tableKey
    have below : ∀ place ∈ positions, place < shape.columns.length := by
      rcases List.mem_append.mp inside with first | later
      · split at first
        · cases first
        · rw [List.mem_singleton.mp first]; exact primary
      · exact (unique positions later).2
    simp only [UniqueKey.ofColumns, UniqueKey.readsBelow, List.all_map, List.all_eq_true, Function.comp,
      KeyTerm.readsBelow, decide_eq_true_eq, Option.all_none, Bool.and_true]
    exact below
  · obtain ⟨object, inside, kept⟩ := List.mem_filterMap.mp indexKey
    have supported := valid.object inside
    cases entry : object.entry with
    | table _ | view _ => simp [entry] at kept
    | trigger _ => simp [entry] at kept
    | index found =>
      simp only [entry, Bool.and_eq_true, beq_iff_eq] at kept
      split at kept <;> try contradiction
      rename_i same
      cases kept
      simp only [CatalogObject.supported, entry, Bool.and_eq_true, Bool.and_eq_true] at supported
      rw [(by simpa using same.1 : found.table = position), present] at supported
      exact CatalogIndex.uniqueKey_readsBelow (by simpa using supported.2)

/-- For every admitted database and target, the database meets {name}`Database.AddColumnCondition`: if the
target holds a table, its rows are wide and each unique key of the table reads only columns below its
width. A target without a table requires nothing. Proof sketch: {name}`Database.Admitted`
for the rows, and {name}`Catalog.Valid.uniqueKeys_readsBelow` for the keys of the valid catalog. -/
theorem Database.addColumnCondition_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (target : Nat) : database.AddColumnCondition target :=
  fun table present => ⟨admitted.rowsWide target table present,
    admitted.catalogSupported.uniqueKeys_readsBelow (Database.tableAt_of_table present)⟩

/-- The condition of ADD COLUMN on the width, for all three atoms: if the target holds a table,
each of its rows has one cell for each column ({name}`Table.RowsWide`). Without it the new cell
goes to the position of an old column. A target without a table requires nothing. Today it is an
atom of {lit}`Database.Admitted`, and the model does not prove that the runs keep it. -/
def Database.RowsWideAt (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table → table.RowsWide

/-- The condition of ADD COLUMN for "checks hold": if the target holds a table, each CHECK
constraint of the table ({name}`CatalogTable.allChecks`) reads only columns below the width of the
table ({name}`Resolved.Expr.readsBelow`). Without it a CHECK that reads a missing column, which
reads NULL and passes, reads the new cell after ADD COLUMN. A fact of the catalog: {name}`CatalogTable.supported`
requires it of each table, so {name}`Catalog.Valid` gives it. -/
def Database.ChecksReadBelowAt (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table →
    ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true

/-- For every database whose catalog is valid and target, the database meets
{name}`Database.ChecksReadBelowAt`: if the target holds a table, each CHECK constraint of the table reads
below its width. A target without a table requires nothing. Proof sketch: a supported table has that
fact ({name}`CatalogTable.SupportedFacts`). -/
theorem Database.checksReadBelowAt_of_valid {limits : Limits} {database : Database}
    (valid : database.catalog.Valid limits) (target : Nat) : database.ChecksReadBelowAt target := by
  intro table present
  obtain ⟨_, _, _, _, _, _, _, checks⟩ := (CatalogTable.supported_iff _ _).mp
    (valid.tableSupported (Database.tableAt_of_table present))
  exact checks

/-- For every admitted database and target, the database meets {name}`Database.RowsWideAt`: if the target
holds a table, each row of the table has a cell for each column. A target without a table requires
nothing. Proof sketch: {name}`Database.Admitted` has the fact for every table. -/
theorem Database.rowsWideAt_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (target : Nat) : database.RowsWideAt target :=
  fun table present => admitted.rowsWide target table present

/-- The target condition applies to every matching table. Proof sketch: unfold the predicate. -/
theorem Database.RowsWideAt_iff (database : Database) (target : Nat) :
    database.RowsWideAt target ↔
    ∀ table, database.table target = some table → table.RowsWide := by rfl

/-- Each check on the selected table reads within its declared width.
Proof sketch: unfold the read bound at the given table. -/
theorem Database.ChecksReadBelowAt_iff (database : Database) (target : Nat) :
    database.ChecksReadBelowAt target ↔ ∀ table, database.table target = some table →
      ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true := by rfl

end Belay.Sqlite.Model
