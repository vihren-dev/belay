module

import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import Belay.Sqlite.Model.Query.Calm.ReadinessLaws
public import Belay.Sqlite.Model.Mutation.Writes.InsertFitsLaws
public import Belay.Sqlite.Model.Mutation.Writes.InsertCells
import all Belay.Sqlite.Model.Mutation.Writes.InsertCells
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Writes.UpsertInsertedLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every keys, table and rows that satisfy {name}`InsertFits`: the readiness check of the table and the values
({name}`LiteralData.insertReady`) passes. In plain words, rows that fit the table pass this one check; the step of an
INSERT also checks its subqueries and its cells. Proof sketch: every prefix of the inserted rows satisfies the constraints
({name}`LiteralData.constraints_of_appended`), and the other parts of the check are fields of {name}`InsertFits`. -/
theorem insertReady_of_fits {keys : List UniqueKey} {table : Table} {values : List (List Value)}
    (fits : InsertFits keys table values) :
    LiteralData.insertReady keys table values (LiteralData.inserted table values) = true := by
  have passes : LiteralData.constraints keys (LiteralData.inserted table values) = true := by
    simp [LiteralData.constraints, fits.notNull, fits.typed, fits.checked, fits.keysDistinct]
  obtain ⟨added, appended⟩ := LiteralData.inserted_rows_prefix table values
  have before := LiteralData.constraints_of_appended (LiteralData.shape_inserted table values) appended passes
  simp [LiteralData.insertReady, LiteralData.tableReady, before, fits.aliasInteger, fits.stored, fits.rowidsBounded]

/-- For every context and rows of known values ({name}`Resolved.Cell.value`), the rows are ready
({name}`Resolved.cellsReady`): a known value is no expression that may fail. -/
theorem cellsReady_values (context : Resolved.EvalContext) (rows : List (List Value)) :
    Resolved.cellsReady context (rows.map (·.map Resolved.Cell.value)) = true := by
  have none : (rows.map (·.map Resolved.Cell.value)).flatten.filterMap Resolved.Cell.expression? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro cell member
    simp only [List.mem_flatten, List.mem_map] at member
    obtain ⟨_, ⟨row, _, rfl⟩, found⟩ := member
    obtain ⟨value, _, rfl⟩ := List.mem_map.1 found
    exact Resolved.Cell.expression?_value value
  simp [Resolved.cellsReady, none, Resolved.anyMayFail_nil]

/-- An empty row of fixed cells passes readiness. Proof sketch: reduce the empty test. -/
theorem Resolved.cellsReady_empty (context : Resolved.EvalContext) :
    Resolved.cellsReady context [[]] = true := by
  simp [Resolved.cellsReady, Resolved.anyMayFail_nil]

end Belay.Sqlite.Model
