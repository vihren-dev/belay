module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Query.Calm.EntryConflictLaws
import Belay.Sqlite.Model.Query.Calm.RowCheckLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.UniqueKeyLaws
import Belay.Sqlite.Model.Expressions.IntegrityCheckKeysLaws

public section

set_option doc.verso true

/-! The laws of the key conflicts of {lit}`integrity_check` (ADR 0019, D2): in a row with no NULL
in a NOT NULL column, an entry conflicts exactly when the keys are equal for the writes
({lit}`LiteralData.keyEqual`), which is symmetric; and in an admitted table no two rows have
equal rowid aliases, which have no index to check. -/

namespace Belay.Sqlite.Model

/-- For every key and two rows, {name}`LiteralData.keyEqual` does not depend on the order of the
rows.
Proof sketch: the filters are a conjunction, and each term compares with {name}`keyCellsEqual_comm`.
-/
theorem keyEqual_comm (key : UniqueKey) (first second : Row) :
    LiteralData.keyEqual key first second = LiteralData.keyEqual key second first := by
  unfold LiteralData.keyEqual
  rw [Bool.and_comm (LiteralData.keyApplies key first)]
  congr 1
  congr 1
  funext term
  cases LiteralData.termValue first term.term <;> cases LiteralData.termValue second term.term <;>
    simp [keyCellsEqual_comm]

/-- For every columns, key and two rows such that the first row holds no NULL in a NOT NULL
column (at each position with a NOT NULL column, its cell, if any, is not NULL): the entries
conflict for {lit}`integrity_check` ({name}`entryConflict`) exactly when the keys are equal for
the writes ({name}`LiteralData.keyEqual`). Proof sketch: a NULL term of the first row is then not
a NOT NULL column, so both sides are false; otherwise each term compares the same. -/
theorem entryConflict_eq_keyEqual (columns : List CatalogColumn) (key : UniqueKey) (first second : Row)
    (clean : ∀ position column, columns[position]? = some column → column.notNull = true →
      LiteralData.read first position ≠ some .null) :
    entryConflict columns key first second = LiteralData.keyEqual key first second := by
  rw [entryConflict_eq_cells columns key first second clean]
  rfl

/-- For every admitted table ({name}`Table.Admitted`) with the rowid alias at {lit}`position`: no
two rows of the table, in either order of the list, have equal keys on the alias
({name}`LiteralData.keyEqual`). Proof sketch: the alias holds the rowid ({name}`Row.Aliased`),
integers are equal under a collation only when they are equal, and the rowids are distinct. -/
theorem Table.aliasKeyUnique {table : Table} {position : Nat} (admitted : table.Admitted)
    (alias : table.shape.rowidAlias = some position) :
    table.rows.Pairwise fun first second =>
      LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns [position]) first second = false := by
  have distinct := (Table.rowidsDistinct_iff_nodup table).mp admitted.rowidsDistinct
  have aliased := (Table.RowsAliased_iff_forall table).mp admitted.rowsAliased
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct
  refine distinct.imp_of_mem fun {first second} firstMember secondMember different => ?_
  have firstCell := (Row.Aliased_iff _ _).mp (aliased first firstMember) position alias
  have secondCell := (Row.Aliased_iff _ _).mp (aliased second secondMember) position alias
  cases equal : LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns [position]) first second
  · rfl
  · simp [LiteralData.keyEqual, UniqueKey.ofColumns_eq, LiteralData.termValue_eq, firstCell,
      secondCell, LiteralData.keyCellsEqual_iff] at equal
    exact absurd (Collation.compare_integer_eq _ _ _ equal.2) different

end Belay.Sqlite.Model
