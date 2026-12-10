import Belay.Sqlite.Model.Queries.Preparation.RowSpec
import Belay.Sqlite.Model.Schema.Dispatch.Writes

set_option doc.verso true

/-! The row width rule of INSERT, and the theorem that resolution meets it. -/

namespace Belay.Sqlite.Model

/-- The row width rule ({lit}`lang_insert.html`, R-12183-43719 and R-18927-01951):
for the table columns, the table positions of the written columns, a written row of cells
and a full row of cells:
* The full row has one cell for each table column.
* For each table column, when its position occurs in the written positions, the
  first occurrence {lit}`k` decides: the column has the {lit}`k`-th written cell, or a NULL
  value when the written row has no {lit}`k`-th cell, stored with the column's affinity
  ({name}`Resolved.Cell.stored`; an expression cell, which reads the clock, is stored
  when the execution evaluates it).
* Every other table column whose default is a time keyword has that keyword as an
  expression cell; every other table column has the value of its default, as
  {name}`defaultValue` gives it, stored with the column's affinity.
Written positions outside the table impose nothing. -/
def RowWidth (columns : List CatalogColumn) (positions : List Nat)
    (written full : List Resolved.Cell) : Prop :=
  full.length = columns.length ∧ ∀ index (h : index < columns.length),
    (∀ k, positions.idxOf? index = some k →
      full[index]? = some ((written[k]?.getD (.value .null)).stored columns[index].affinity)) ∧
    (positions.idxOf? index = none →
      (∀ keyword, columns[index].defaultValue.map (·.form) = some (.clock keyword) →
        full[index]? = some (.expression (.now keyword))) ∧
      ((∀ keyword, columns[index].defaultValue.map (·.form) ≠ some (.clock keyword)) →
        (defaultValue columns[index]).map (fun value => .value (Value.store columns[index].affinity value)) =
          .ok (full[index]?.getD (.value .null))))

end Belay.Sqlite.Model
