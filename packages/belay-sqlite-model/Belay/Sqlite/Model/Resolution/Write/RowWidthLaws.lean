module

import all Belay.Sqlite.Model.Resolution.Write.Writes
import all Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Write.ResolveWrites
public import Belay.Sqlite.Model.Resolution.Write.InsertCells
import all Belay.Sqlite.Model.Resolution.Write.InsertCells
import all Belay.Sqlite.Model.Resolution.Write.ResolveWrites
import all Belay.Sqlite.Model.Resolution.Scope.ResolveAll
import Belay.Sqlite.Model.Resolution.Scope.ResolveAllLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Resolution.Write.WriteStagesLaws
import Belay.Sqlite.Model.Resolution.Scope.ResolveAllFromLaws

public section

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

/-- For all inputs, a successful {name}`fullCells` gives cells that satisfy
{name}`RowWidth` for the written cells. Proof sketch: {name}`resolveAllFrom_ok` gives the
length and the cell of each column, which is the stored written cell, the time keyword of
a time default, or the stored default. -/
theorem fullCells_rowWidth (columns : List CatalogColumn) (positions : List Nat)
    (written cells : List Resolved.Cell) (ok : fullCells columns positions written = .ok cells) :
    RowWidth columns positions written cells := by
  unfold fullCells resolveAll at ok
  obtain ⟨length, each⟩ := resolveAllFrom_ok _ 0 columns cells ok
  refine ⟨by simpa using length, fun index h => ?_⟩
  obtain ⟨cell, hcell, step⟩ := each index columns[index] (List.getElem?_eq_getElem h)
  simp only [Nat.zero_add] at step
  constructor
  · intro k hk
    rw [hk] at step
    simp only at step
    cases step
    exact hcell
  · intro hk
    rw [hk] at step
    simp only at step
    unfold omittedCell at step
    constructor
    · intro keyword clock
      split at step
      · rename_i found
        rw [found] at clock
        cases clock
        cases step
        exact hcell
      all_goals
        rename_i found
        rw [found] at clock
        cases clock
    · intro notClock
      split at step
      · rename_i keyword _ found
        exact absurd (by rw [found]; rfl) (notClock keyword)
      all_goals
        cases hdefault : defaultValue columns[index] with
        | error cause => rw [hdefault] at step; cases step
        | ok default =>
          rw [hdefault] at step
          cases step
          simp [hcell, Except.map]

/-- Whenever INSERT resolves to an insert statement:
* The output catalog equals the input catalog.
* {name}`Catalog.findTable` finds the named table at the position in the statement.
* For each output row, some list of positions and some list of cells satisfy
  {name}`RowWidth` for the table's columns and that row. The theorem leaves the
  connection between these lists and the INSERT input unspecified.

Proof sketch: in the insert branch, {name}`resolveAllFrom_ok` identifies each
output row as a result of {name}`fullCells`. Apply {name}`fullCells_rowWidth` to that row. -/
theorem resolveInsert_rowWidth (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries resolvedSubqueries : List Resolved.Query)
    (shapes : SubqueryShapes) (position : Nat) (full : List (List Resolved.Cell))
    (columns : List (Resolved.Expr × String))
    (ok : resolveInsert context catalog tableName names rows conflicts algorithm returning subqueries shapes =
      .ok (.insert position full columns resolvedSubqueries, after)) :
    after = catalog ∧ ∃ table, catalog.findTable tableName = some (position, table) ∧
      ∀ row ∈ full, ∃ positions written, RowWidth table.columns positions written row := by
  unfold resolveInsert resolveInsertTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals (try (first | (simp at ok; done) | (cases ok; done)))
  cases ok
  obtain ⟨table, found, positions, written, rows_ok⟩ : ∃ table, catalog.findTable tableName = some (position, table) ∧
      ∃ positions written, resolveAll (fun _ row => fullCells table.columns positions row) written = Except.ok full :=
    ⟨_, ‹_›, _, _, ‹_›⟩
  refine ⟨rfl, table, found, fun row member => ?_⟩
  unfold resolveAll at rows_ok
  obtain ⟨length, each⟩ := resolveAllFrom_ok _ 0 written _ rows_ok
  obtain ⟨r, hr⟩ := List.getElem?_of_mem member
  have hlen : r < written.length := by
    have := (List.getElem?_eq_some_iff.mp hr).1; omega
  obtain ⟨value, hvalue, step⟩ := each r written[r] (List.getElem?_eq_getElem hlen)
  rw [hr] at hvalue
  cases hvalue
  exact ⟨positions, written[r], fullCells_rowWidth _ _ _ _ step⟩

end Belay.Sqlite.Model
