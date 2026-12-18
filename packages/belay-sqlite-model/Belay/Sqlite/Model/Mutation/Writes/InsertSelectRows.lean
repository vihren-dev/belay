module

import Belay.Sqlite.Model.Mutation.Writes.InsertCells
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Storage, collection and transfer of INSERT SELECT source rows (ADR 0019, D4). -/

namespace Belay.Sqlite.Model

/-- The value of a cell of INSERT from a query for the column of the affinity, over one row of the
query: a result column of the row stored with the affinity ({name}`Value.store`), or a cell that does
not read the query ({name}`Resolved.Cell.valueAt`). -/
def Resolved.SourceCell.valueOver (context : Resolved.EvalContext) (affinity : Affinity) (row : List Value) :
    Resolved.SourceCell → Value
  | .source column => Value.store affinity (row.getD column .null)
  | .cell fixed => fixed.valueAt context affinity

/-- The full rows that an INSERT from a query writes for the rows of a production, in table order
({name}`Resolved.SourceCell.valueOver`). -/
def insertSelectRows (context : Resolved.EvalContext) (columns : List CatalogColumn) (cells : List Resolved.SourceCell)
    (rows : List (List Value)) : List (List Value) :=
  rows.map fun row => cells.zipIdx.map fun (cell, index) =>
    cell.valueOver context ((columns[index]?.map CatalogColumn.affinity).getD .blob) row

/-- Whether SQLite collects the rows of the query before it writes the first one: the query or a
subquery reads the written table, a trigger of INSERT on the table exists, or the INSERT has
{lit}`RETURNING`, which SQLite runs as a trigger. -/
def Resolved.Statement.collectsSource (target : Nat) (query : Resolved.Query) (subqueries : List Resolved.Query)
    (returning : List (Resolved.Expr × String)) (rules : Option Resolved.WriteRules) : Bool :=
  query.readsTable target || subqueries.any (·.readsTable target) || !returning.isEmpty ||
    rules.any fun rules => rules.programs.any fun program => program.table == target && program.event == .insert

/-- The rowids of the source rows when SQLite may copy the rows of the query by its transfer
optimization ({lit}`xferOptimization` of {lit}`sqlite3Insert`), else none. The optimization applies to
a statement of the form {lit}`INSERT INTO t SELECT * FROM s`: no column list, no filter, no window, no
grouping, one other table as the source, and no trigger or key rule. When the written table has an
index and no rowid alias, SQLite then writes each row under the rowid that it has in the source,
which the model does not describe ({lit}`insertSelectTransferReady`). The model takes every query of
this form that fills each column in order from the columns of the source in order, also one that lists
those columns, as a candidate; a query with another result column, such as {lit}`abs(x)`, is not one. -/
def insertSelectTransferRowids (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query) (table : Table)
    (database : Database) (rules : Option Resolved.WriteRules) : Option (List Int) :=
  match query.sources with
  | [{ source := .table position, .. }] =>
    if position != target && rules.isNone && !table.shape.withoutRowid && table.shape.rowidAlias.isNone &&
        !(database.catalog.accessKeys target table.shape).isEmpty && query.filter.isNone && !query.aggregate &&
        query.compound.isNone && query.distinct.isNone && query.orderBy.isEmpty && query.limit.isNone &&
        query.limitParameter.isNone && query.offset == 0 && query.offsetParameter.isNone &&
        cells == (List.range table.shape.columns.length).map Resolved.SourceCell.source &&
        query.columns == (List.range table.shape.columns.length).map fun position => .scalar (.column position) then
      (database.table position).map fun source => source.scanRows.map (·.rowid)
    else none
  | _ => none

end Belay.Sqlite.Model
