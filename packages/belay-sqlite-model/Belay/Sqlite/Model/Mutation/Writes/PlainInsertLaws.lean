module

public import Belay.Sqlite.Model.Mutation.Writes.InsertCells
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.InsertCells
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws

public section

set_option doc.verso true

/-! The row added by a plain INSERT and its parameter values (ADR 0017, S6). -/

namespace Belay.Sqlite.Model

/-- For every table without a generated column whose rowid alias is absent or the first column, and
every row whose first cell is an integer: the rows after inserting it are the old rows and one row
with the cells as supplied. The rowid is {name}`LiteralData.newRowid`. Proof sketch: the alias cell
is already the integer rowid and no generated column changes a cell. -/
theorem LiteralData.inserted_plain (table : Table) (first : Int) (rest : List Value)
    (noGenerated : ∀ column ∈ table.shape.columns, column.generated = none)
    (alias : table.shape.rowidAlias = none ∨ table.shape.rowidAlias = some 0) :
    (LiteralData.inserted table [.integer first :: rest]).rows =
      table.rows ++ [⟨LiteralData.newRowid table (.integer first :: rest), .integer first :: rest⟩] := by
  simp only [LiteralData.inserted, LiteralData.insertRow, List.foldl_cons, List.foldl_nil, LiteralData.newCells]
  rw [LiteralData.generatedCells_plain _ _ noGenerated]
  rcases alias with none | some
  · simp [none]
  · have : LiteralData.newRowid table (.integer first :: rest) = first := by
      simp [LiteralData.newRowid, some]
    simp [some, this]

/-- For every clock value, counters, two bound values and two columns: the row that a plain INSERT
with the two parameters supplies is the two bound values, each stored with the affinity of its
column. Proof sketch: the parameters of the context are the bound values. -/
theorem rowsAt_two_parameters (value : Int) (counters : Counters) (database : Database)
    (first second : CatalogColumn) (a b : Value) :
    Resolved.rowsAt (Resolved.statementContext value counters [a, b] database []) [first, second]
      [[.expression (.parameter 1), .expression (.parameter 2)]] =
      [[Value.store first.affinity (boundValue a), Value.store second.affinity (boundValue b)]] := by
  simp [-Resolved.statementContext_nil, Resolved.rowsAt, Resolved.Cell.valueAt, List.zipIdx,
    Resolved.Expr.eval_parameter, parameterValue_eq, Resolved.statementContext_parameters]

/-- For every counters, database and three values: the resolved row of an INSERT of the three
parameters {lit}`?1`, {lit}`?2` and {lit}`?3` into a table with three columns is the one row of
the three values that each column stores under its affinity. Proof sketch: unfold the row, the
cells and the three parameters. -/
theorem rowsAt_three_parameters (value : Int) (counters : Counters) (database : Database)
    (first second third : CatalogColumn) (a b c : Value) :
    Resolved.rowsAt (Resolved.statementContext value counters [a, b, c] database []) [first, second, third]
      [[.expression (.parameter 1), .expression (.parameter 2), .expression (.parameter 3)]] =
      [[Value.store first.affinity (boundValue a), Value.store second.affinity (boundValue b),
        Value.store third.affinity (boundValue c)]] := by
  simp [-Resolved.statementContext_nil, Resolved.rowsAt, Resolved.Cell.valueAt, List.zipIdx,
    Resolved.Expr.eval_parameter, parameterValue_eq, Resolved.statementContext_parameters]

/-- For every table without a generated column whose rowid alias is absent or at one position, every
supplied cells, every rowid and every other position: the cell of the new row at the other position
is the supplied cell. Proof sketch: no generated column changes a cell, and only the alias position
may change to the rowid. -/
theorem LiteralData.newCells_getElem?_of_plain (table : Table) (values : List Value) (rowid : Int)
    (noGenerated : ∀ column ∈ table.shape.columns, column.generated = none)
    {position : Nat} (alias : table.shape.rowidAlias = none ∨ table.shape.rowidAlias = some position)
    {other : Nat} (different : other ≠ position) :
    (LiteralData.newCells table values rowid)[other]? = values[other]? := by
  unfold LiteralData.newCells
  rw [LiteralData.generatedCells_plain _ _ noGenerated]
  rcases alias with none | some
  · simp [none]
  · simp [some, List.getElem?_set_ne (Ne.symm different)]

/-- For every table and every cells: the rows after inserting one row are the old rows and one new
row, whose rowid is {name}`LiteralData.newRowid` and whose cells are {name}`LiteralData.newCells`.
Proof sketch: unfold the insertion of a single row. -/
theorem LiteralData.inserted_single_rows (table : Table) (values : List Value) :
    (LiteralData.inserted table [values]).rows = table.rows ++
      [⟨LiteralData.newRowid table values,
        LiteralData.newCells table values (LiteralData.newRowid table values)⟩] := by
  simp [LiteralData.inserted, LiteralData.insertRow]

/-- For every table and rows, {name}`LiteralData.inserted` keeps the catalog entry of the table.
Proof sketch: induction on the rows; {name}`LiteralData.insertRow` changes only the rows. -/
theorem LiteralData.inserted_shape (table : Table) (rows : List (List Value)) :
    (LiteralData.inserted table rows).shape = table.shape := by
  unfold LiteralData.inserted
  induction rows generalizing table with
  | nil => rfl
  | cons values rest ih => exact (ih _).trans rfl

end Belay.Sqlite.Model
