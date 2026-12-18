import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Catalog.Exec

set_option doc.verso true

/-! Writes that store rows: {name}`Belay.Sqlite.Model.Database.setRows` keeps conformance when
the new rows are valid, and writes to distinct positions commute. -/

namespace Belay.Sqlite.Model

/-- For every conforming database, position, table in its view and rows: if the table with
the rows satisfies {name}`Table.Admitted`, then storing the rows at the position
({name}`Database.setRows`) conforms to the same catalog. Use this for one-table writes.
The proof separates the changed position from the others. -/
theorem Conforms.setRows {database : Database} {position : Nat} {table : Table} {rows : List Row}
    (conforms : Conforms profile catalog database) (present : database.table position = some table)
    (valid : ({ table with rows } : Table).Admitted) : Conforms profile catalog (database.setRows position rows) := by
  obtain ⟨same, admitted⟩ := conforms
  subst same
  have length := admitted.rowsShaped.1
  have found : database.catalog.tableAt position = some table.shape := by
    cases h : database.catalog.tableAt position with
    | none => simp [Database.table, h] at present
    | some shape =>
      simp only [Database.table, h, Option.map_some, Option.some.injEq] at present
      rw [← present]
  have below : position < database.rows.length := by
    unfold Catalog.tableAt at found
    cases h : database.catalog[position]? with
    | none => simp [h] at found
    | some _ => exact length ▸ (List.getElem?_eq_some_iff.mp h).1
  refine ⟨rfl, Database.Admitted.ofTables admitted.catalogSupported
    ⟨by simp [Database.setRows, length], fun other => ?_⟩ fun other => ?_⟩
  · intro absent
    change database.catalog.tableAt other = none at absent
    by_cases equal : other = position
    · subst other
      simp [absent] at found
    · simpa [Database.setRows, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm equal)] using
        admitted.rowsShaped.2 other absent
  · intro result found
    by_cases equal : other = position
    · subst other
      rw [Database.table_setRows rows present below] at found
      cases found
      exact valid
    · rw [Database.table_setRows_other database rows equal] at found
      exact admitted.table found

/-- For every database, two distinct positions and two row lists, storing the rows in
either order gives the same database. Use this equality for independent writes. Proof
sketch: only the row lists differ, and {lit}`List.set` at distinct positions commutes. -/
theorem Database.setRows_comm (database : Database) (first second : Nat)
    (firstRows secondRows : List Row) (different : first ≠ second) :
    (database.setRows first firstRows).setRows second secondRows =
      (database.setRows second secondRows).setRows first firstRows := by
  simp only [Database.setRows, Database.mk.injEq, true_and]
  exact List.set_comm _ _ different

/-- For every table, appending no columns gives the same table, including its
rows and keys. The proof unfolds the table and row operations. -/
theorem Table.appendColumns_nil (table : Table) : table.appendColumns [] = table := by
  cases table
  simp [Table.appendColumns, Row.appendValues]

/-- For every table and two column/value lists, consecutive extensions equal one
extension by their concatenation. The proof distributes row mapping over append. -/
theorem Table.appendColumns_append (table : Table) (first second : List (CatalogColumn × Value)) :
    (table.appendColumns first).appendColumns second = table.appendColumns (first ++ second) := by
  simp [Table.appendColumns, Row.appendValues, List.map_map,
    List.append_assoc, Function.comp_def]

end Belay.Sqlite.Model
