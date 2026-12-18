module

public import Belay.Sqlite.Model.Mutation.Writes.InsertSelectRows
import all Belay.Sqlite.Model.Mutation.Writes.InsertSelectRows
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every rows that have as many cells as the target columns and that are stored in the form of the
columns ({name}`Row.Stored`): the full rows of an INSERT from a query whose cells are the result columns in
order ({name}`insertSelectRows`) are the rows. In plain words, an INSERT that selects every column in order
changes no cell when the cells are already in the stored form of the target. Proof sketch: each cell is
{name}`Value.store` of the result cell with the affinity of its column, which is the cell. -/
theorem insertSelectRows_copy (context : Resolved.EvalContext) (columns : List CatalogColumn) (rows : List (List Value))
    (wide : ∀ row ∈ rows, row.length = columns.length)
    (stored : ∀ row ∈ rows, (⟨0, row⟩ : Row).Stored columns) :
    insertSelectRows context columns ((List.range columns.length).map Resolved.SourceCell.source) rows = rows := by
  unfold insertSelectRows
  conv => rhs; rw [← List.map_id rows]
  apply List.map_congr_left
  intro row member
  apply List.ext_getElem?
  intro position
  have length := wide row member
  by_cases inside : position < columns.length
  · have atRow : row[position]? = some (row.getD position .null) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : position < row.length)]
      rfl
    have atColumn : columns[position]? = some columns[position] := List.getElem?_eq_getElem inside
    have fixed := (Row.Stored_iff _ _).mp (stored row member) position columns[position] _ atColumn atRow
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range inside, Option.map_some,
      Nat.zero_add, atColumn, Resolved.SourceCell.valueOver]
    simp only [Option.getD_some, id_eq, fixed]
    exact atRow.symm
  · have outside : row.length ≤ position := by omega
    simp [inside, List.getElem?_eq_none outside]

/-- A transfer that copies rowids directly is unavailable when write programs run.
Proof sketch: the transfer condition requires the absence of write rules. -/
theorem insertSelectTransferRowids_withRules (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query)
    (table : Table) (db : Database) (rules : Resolved.WriteRules) :
    insertSelectTransferRowids target cells query table db (some rules) = none := by
  unfold insertSelectTransferRowids
  split <;> simp

/-- A target with a rowid alias never needs an implicit transfer of rowids.
Proof sketch: a table source fails the alias test and all other sources return no transfer. -/
theorem insertSelectTransferRowids_alias (target : Nat) (cells : List Resolved.SourceCell)
    (query : Resolved.Query) (table : Table) (database : Database) (rules : Option Resolved.WriteRules)
    {position : Nat} (alias : table.shape.rowidAlias = some position) :
    insertSelectTransferRowids target cells query table database rules = none := by
  unfold insertSelectTransferRowids
  split <;> simp [alias]

/-- A nonempty RETURNING list forces source collection.
Proof sketch: the nonempty list sets the collection flag regardless of the other tests. -/
theorem Resolved.Statement.collectsSource_cons (target : Nat) (query : Resolved.Query)
    (subs : List Resolved.Query) (head : Resolved.Expr × String) (tail : List (Resolved.Expr × String))
    (rules : Option Resolved.WriteRules) :
    Resolved.Statement.collectsSource target query subs (head :: tail) rules = true := by
  simp [Resolved.Statement.collectsSource]

end Belay.Sqlite.Model
