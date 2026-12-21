import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Schema.Columns.PreservationLaws
import Belay.Sqlite.Model.Queries.Preparation.ModelLaws

set_option doc.verso true

/-! Structural lookup, update and projection facts need no application contract. -/

namespace Belay.Sqlite.Model

/-- For every valid catalog under the profile's limits, {name}`Catalog.emptyDatabase`
satisfies {name}`Conforms`, including the empty catalog. Use it as an empty-data
witness; additional invariants require a separate proof. The proof separates
positions with and without a table; empty rows satisfy row validity. -/
theorem Catalog.emptyDatabase_conforms (valid : catalog.Valid profile.limits) :
    Conforms profile catalog catalog.emptyDatabase := by
  have empty : ∀ position, (catalog.map fun _ => ([] : List Row)).getD position [] = [] := by
    intro position
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases catalog[position]? <;> rfl
  refine ⟨rfl, Database.Admitted.ofTables valid ⟨by simp [Catalog.emptyDatabase], fun position _ => empty position⟩ ?_⟩
  intro position table present
  cases found : catalog.tableAt position with
  | none => simp [Catalog.emptyDatabase, Database.table, found] at present
  | some shape =>
    simp only [Catalog.emptyDatabase, Database.table, found, Option.map_some, Option.some.injEq] at present
    subst table
    exact Table.Admitted.ofEmpty (empty position)

/-- For every before/after table and name list, assume {name}`TableExtends`,
one old cell per original column in every old row, and old {name}`Covers`.
Then the two projections are equal, including rowids, duplicates and every cell.
With no rows width is vacuous; with no names coverage is vacuous and rowids remain.
Use this to prove view preservation. The proof retains old column positions and
uses row width to read their cells before the appended values. -/
theorem TableExtends.project (extension : TableExtends before after)
    (width : ∀ row ∈ before.rows, row.values.length = before.shape.columns.length)
    (covered : Covers before names) : after.project names = before.project names := by
  obtain ⟨columns, rfl⟩ := extension
  simp only [Table.project, Table.appendColumns, List.map_map]
  apply List.map_congr_left
  intro row member
  apply Prod.ext
  · rfl
  · apply List.map_congr_left
    intro name named
    obtain ⟨index, found⟩ := covered name named
    obtain ⟨⟨position, column⟩, located, rfl⟩ := Option.map_eq_some_iff.mp found
    have afterFound : columnPosition (before.shape.columns ++ columns.map Prod.fst) name = some position := by
      simp [columnPosition, findPosition_append (columns.map Prod.fst) located]
    have bound : position < row.values.length := by
      rw [width row member]
      exact findPosition_lt located
    simp [Row.appendValues, found, afterFound, List.getElem?_append_left bound]

end Belay.Sqlite.Model
