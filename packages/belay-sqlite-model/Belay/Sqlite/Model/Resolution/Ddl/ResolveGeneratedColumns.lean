module

import Belay.Sqlite.Model.Resolution.Ddl.GeneratedColumns
import Belay.Sqlite.Model.Resolution.Scope.Values
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Scope
public import Belay.Sqlite.Model.Resolution.Scope.ValueIssue
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The generated columns of CREATE TABLE (ADR 0014, D5), resolved as SQLite's
{lit}`sqlite3EndTable` resolves them: after the CHECK constraints, each expression over the
table's columns alone, with aggregates as misuse, without the rowid, and under the profile's
{lit}`DQS_DDL`. Checked natively with 3.51.0. -/

namespace Belay.Sqlite.Model

/-- The expression of the generated constraint of a definition, or none. -/
def Syntax.ColumnDefinition.generatedExpression (definition : Syntax.ColumnDefinition) : Option (Nat × Syntax.Expr) :=
  definition.constraints.zipIdx.findSome? fun (constraint, item) => match constraint with
    | .generated expression _ => some (item, expression)
    | .notNull _ | .primaryKey .. | .unique _ | .default .. | .collate _ | .check .. | .references .. | .deferral _ => none

/-- The positions of the generated columns that settle when each generated column waits for
the generated columns that it reads: after one pass per generated column, a column that is
not settled is on a loop. The passes use structural recursion, so the kernel reduces them. -/
def settledGenerated (columns : List CatalogColumn) : List Nat :=
  let generated := columns.zipIdx.filterMap fun (column, position) =>
    column.generated.map fun how => (position, how.expression.reads columns.length)
  let isGenerated := fun position => generated.any (·.1 == position)
  generated.foldl (fun settled _ => generated.filterMap fun (position, reads) =>
    if reads.all fun read => !isGenerated read || settled.contains read then some position else none) []

/-- Whether the generated columns of the table have no loop ({name}`settledGenerated`). -/
def CatalogTable.generatedLoopFree (table : CatalogTable) : Bool :=
  (settledGenerated table.columns).length == (table.columns.filter (·.generated.isSome)).length

/-- The table with the expression of each generated column resolved over the scope, in
column order (issue path {lit}`[1, column, 2, item, 0]`); a loop is
{name}`RestrictionKind.generatedLoop`, which SQLite reports while CREATE TABLE runs. -/
def resolveGeneratedColumns (dqs : Bool) (scope : Scope) (table : CatalogTable)
    (definitions : List Syntax.ColumnDefinition) : Except ValueIssue CatalogTable := do
  let columns ← (table.columns.zip definitions).zipIdx.mapM fun ((column, definition), position) =>
    match column.generated, definition.generatedExpression with
    | some how, some (item, expression) =>
      (fun resolved => { column with generated := some { how with expression := resolved } }) <$>
        (resolveGeneratedExpression dqs scope expression).mapError (·.under [1, position, 2, item, 0])
    | some _, none | none, some _ | none, none => .ok column
  let resolved := { table with columns := columns ++ table.columns.drop definitions.length }
  if resolved.generatedLoopFree then .ok resolved else .error (.restriction [1] .generatedLoop)

end Belay.Sqlite.Model
