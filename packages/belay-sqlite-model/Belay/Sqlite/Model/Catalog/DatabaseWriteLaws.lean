module

public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws

public section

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
  have found := Database.tableAt_of_table present
  have below : position < database.rows.length := by
    rw [Catalog.tableAt_eq] at found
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

/-- For every database and position: if the row list at the position is empty, storing an empty row list
there gives the database. Proof sketch: a position past the row lists is unchanged
({name}`List.set_eq_of_length_le`); otherwise the list at the position is already empty. -/
theorem Database.setRows_nil_of_getD {database : Database} {position : Nat}
    (empty : database.rows.getD position [] = []) : database.setRows position [] = database := by
  unfold Database.setRows
  congr 1
  rcases Nat.lt_or_ge position database.rows.length with below | above
  · have atPosition : database.rows[position] = [] := by simpa [List.getD_eq_getElem?_getD, below] using empty
    rw [← atPosition]
    exact List.set_getElem_self below
  · exact List.set_eq_of_length_le above

end Belay.Sqlite.Model
