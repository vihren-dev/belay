module

public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The execution of UPDATE (ADR 0012, amendment 1, "Execution") and its admission
obligation. The filter and every {lit}`SET` value are evaluated on the old row; each new
value is stored with its column's affinity. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- The affinity of the column at a position, or BLOB, which changes no value, for a
position without a column. -/
def positionAffinity (columns : List CatalogColumn) (position : Nat) : Affinity :=
  ((columns[position]?).map CatalogColumn.affinity).getD .blob

/-- Whether UPDATE selects a row: the filter condition is true on the row
({name}`Resolved.truthy`, R-58095-46013), or there is no filter (R-55869-30521). A
NULL or false condition does not select the row. -/
def selected (context : Resolved.EvalContext) (filter : Option Resolved.Expr) (row : Row) : Bool :=
  filter.all fun condition => Resolved.truthy (condition.eval context row.values)

/-- Normalize an existing stored cell when rewriting its row. Only a
REAL in a NUMERIC column can change. Every other admitted representation
is already a fixed point. -/
def rewriteCell (affinity : Affinity) (value : Value) : Value :=
  match affinity, value with
  | .numeric, .real bits => Value.store .numeric (.real bits)
  | _, _ => value

/-- Apply the ordinary storage policy to every existing cell before
overwriting the assigned positions. Evaluate expressions separately
on the original cells, so they still see their old representations. -/
def normalizeRow (columns : List CatalogColumn) (values : List Value) : List Value :=
  values.mapIdx fun i value => rewriteCell (positionAffinity columns i) value

/-- The positions whose representation can depend on an initial
NUMERIC cell, including generated columns that read other generated
columns. One pass per generated column follows forward references. -/
def numericDependencies (columns : List CatalogColumn) : List Nat :=
  let numeric := columns.zipIdx.filterMap fun (column, pos) =>
    if column.affinity == .numeric then some pos else none
  if numeric.isEmpty then [] else
  let generated := columns.zipIdx.filterMap fun (column, pos) =>
    column.generated.map fun how => (pos, how.expression.reads columns.length)
  generated.foldl (fun known _ => generated.foldl (fun found (pos, dependencies) =>
    if !found.contains pos && dependencies.any (found.contains ·) then pos :: found else found) known) numeric

/-- Can rewriting this table leave a covering index with an earlier
storage class? Check every index that can read a NUMERIC column or a
dependent expression. Conservatively allow for any row to be selected. -/
def riskyRewrite (catalog : Catalog) (target : Nat) (table : Table) : Bool :=
  if table.rows.isEmpty then false else
  let columns := table.shape.columns
  let affected := numericDependencies columns
  !affected.isEmpty &&
    (catalog.accessKeys target table.shape).any (fun (keys, filter) =>
      let key : UniqueKey := { terms := keys, filter }
      (key.reads columns.length).any (affected.contains ·)) &&
    table.rows.any fun row => (normalizeRow columns row.values) != row.values

/-- Only the update arm of an UPSERT can rewrite a stored row. -/
def upsertIndexReady (catalog : Catalog) (target : Nat) (table : Table)
    (clauses : List Resolved.ConflictClause) : Bool :=
  !(clauses.any (fun c => c.action matches .update ..)) || !riskyRewrite catalog target table

/-- The new row of an assigned row: each assignment sets its position to the value of
its expression on the cells, stored with the column's affinity ({name}`Value.store`).
The rowid stays. Unassigned cells undergo {name}`normalizeRow`. A position beyond the row's width changes nothing.
UPDATE uses the old row as the cells ({lit}`assign`); {lit}`DO UPDATE` uses the old
row followed by the proposed row. The generated columns of the new row are then computed
({name}`generatedCells`). -/
def assignFrom (context : Resolved.EvalContext) (columns : List CatalogColumn) (assignments : List (Nat × Resolved.Expr)) (cells : List Value)
    (row : Row) : Row :=
  { row with values := generatedCells columns (assignments.foldl (fun values (position, expression) =>
      values.set position (Value.store (positionAffinity columns position) (expression.eval context cells))) (normalizeRow columns row.values)) }

/-- The new row of a selected row of UPDATE: {name}`assignFrom` with the old row as the
cells, so each value reads the old row (R-36239-04077, R-40598-36595), and the rowid
stays. Unassigned cells pass through {name}`normalizeRow` (R-40472-60438). -/
def assign (context : Resolved.EvalContext) (columns : List CatalogColumn) (assignments : List (Nat × Resolved.Expr)) (row : Row) : Row :=
  assignFrom context columns assignments row.values row

/-- The rowid of an assigned row: its rowid alias cell, when the table has an alias and the
cell is an integer, so UPDATE of the alias moves the row (slice 5b); the old rowid
otherwise. -/
def movedRowid (alias : Option Nat) (row : Row) : Row :=
  match alias.bind (row.values[·]?) with
  | some (.integer value) => { row with rowid := value }
  | some .null | some (.real _) | some (.text _) | some (.blob _) | none => row

/-- Apply the assignments to every row that {name}`selected` accepts, with the rowid of
{name}`movedRowid`. Retain the order of rows, the cells of other rows and the shape. -/
def updated (context : Resolved.EvalContext) (table : Table) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr) : Table :=
  { table with rows := table.rows.map fun row =>
      if selected context filter row then movedRowid table.shape.rowidAlias (assign context table.shape.columns assignments row)
      else row }

/-- Whether UPDATE gives a selected row a rowid alias that SQLite refuses with
{lit}`datatype mismatch`: the table has an alias, the assignments set it, and its new
cell is not an integer (NULL included). -/
def updateMismatch (context : Resolved.EvalContext) (table : Table) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr) :
    Bool :=
  match table.shape.rowidAlias with
  | none => false
  | some position => assignments.any (·.1 == position) && table.rows.any fun row =>
      selected context filter row && match (assign context table.shape.columns assignments row).values[position]? with
        | some (.integer _) => false
        | some .null | some (.real _) | some (.text _) | some (.blob _) | none => true

/-- Whether each unique key stays distinct across old and new versions of different rows.
{name}`updated` keeps row positions, so a pair at one position contains the old and new
versions of the same row. SQLite can have written either row of a pair of positions first.
Use this check for a plain UPDATE whose final table passes its constraints. -/
def updateKeysOrderIndependent (keys : List UniqueKey) (before after : List Row) : Bool :=
  keys.all fun key => decide ((before.zip after).Pairwise fun left right =>
    keyEqual key left.1 right.2 = false ∧ keyEqual key left.2 right.1 = false)

/-- Require {name}`tableReady` before the write, {name}`aliasReady`, a column at every
assigned position, and a bounded rowid for every row of the updated table ({lit}`result`,
which the execution computes: {name}`updated`). This check does not establish the updated
constraints, which {lit}`checkedWrite` checks. -/
def updateReady (keys : List UniqueKey) (table : Table) (assignments : List (Nat × Resolved.Expr))
    (result : Table) : Bool :=
  tableReady keys table && aliasReady table.shape &&
  assignments.all (fun (position, _) => (table.shape.columns[position]?).isSome) &&
  result.rows.all (fun row => boundedInteger row.rowid)


/-! The execution of DELETE (ADR 0012, amendment 1, slice 3c): the filter is evaluated on
each row, as for UPDATE ({lit}`LiteralData.selected`), and the selected rows are removed. -/


/-- Remove every row that {name}`selected` accepts; without a filter, every row. The
other rows keep their rowids, cells and order, and the shape does not change. With
{lean}`(none : Option Resolved.Expr)` as the filter the result has no rows. -/
def deleted (context : Resolved.EvalContext) (table : Table) (filter : Option Resolved.Expr) : Table :=
  { table with rows := table.rows.filter fun row => !selected context filter row }

end LiteralData

/-! Where the model describes the JSON failures of a statement (ADR 0012, amendment 5,
slice 6b), as a part of the supported-subset check {lit}`statementReady`. A query is
ready when the fault of its run is not {lit}`may` ({lit}`Query.run`). A write is ready only when no
call of its conditions and values may fail: the model gives a write no function error. A
fallible call is a JSON call or a function that can fail ({lit}`Resolved.Expr.isFallibleCall`).
Each check also evaluates the expressions over the row with no cells, which reads NULL
in every column, because SQLite evaluates a constant {lit}`WHERE` term once before it
reads the rows. -/

/-- Whether an UPDATE over the table is ready: no call of {lit}`WHERE` may fail
over a row of the table or over the empty row, no call of a {lit}`SET` value may
fail over a row that {lit}`WHERE` selects, and no {lit}`RETURNING` expression has a
fallible call. -/
def updateJsonReady (context : Resolved.EvalContext) (table : Table) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String)) : Bool :=
  let rows := table.rows.map Row.values
  let chosen := (table.rows.filter (LiteralData.selected context filter)).map Row.values
  !Resolved.anyMayFail context ([] :: rows) filter.toList &&
  !Resolved.anyMayFail context chosen (assignments.map (·.2)) &&
  !(returningExpressions returning).any (·.any Resolved.Expr.isFallibleCall)

/-- Whether a DELETE over the table is ready: no call of {lit}`WHERE` may fail over
a row of the table or over the empty row, and no {lit}`RETURNING` expression has a
fallible call. -/
def deleteJsonReady (context : Resolved.EvalContext) (table : Table) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) : Bool :=
  !Resolved.anyMayFail context ([] :: table.rows.map Row.values) filter.toList &&
  !(returningExpressions returning).any (·.any Resolved.Expr.isFallibleCall)

end Belay.Sqlite.Model
