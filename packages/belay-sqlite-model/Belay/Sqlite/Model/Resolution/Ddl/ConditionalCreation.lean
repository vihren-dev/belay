module

import Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! {lit}`CREATE TABLE IF NOT EXISTS` and {lit}`CREATE INDEX IF NOT EXISTS` (ADR 0030, D3). SQLite
checks the name of the new object in the order of {lit}`resolveCreateTable` and
{lit}`resolveCreateIndex`; when the clause is present and the name check finds the object that
makes the statement a no-op, SQLite stops and reads nothing after the name. The no-op resolves to
{lit}`.drop []` with {lit}`catalog.drop []`, as a no-op of CREATE VIEW
does. Every other case resolves as without the clause. -/

namespace Belay.Sqlite.Model

/-- Whether {lit}`CREATE TABLE IF NOT EXISTS name` is a no-op on the catalog: the name is not
reserved (a reserved name is an error before the name check) and names a table or a view.
An index of the name stays an error, and a trigger has its own namespace. -/
def createTableKept (catalog : Catalog) (name : Identifier) : Bool :=
  !reservedName name && match catalog.find name with
    | some (_, { entry := .table _, .. }) | some (_, { entry := .view _, .. }) => true
    | some (_, { entry := .index _, .. }) | some (_, { entry := .trigger _, .. }) | none => false

/-- Whether {lit}`CREATE INDEX IF NOT EXISTS name ON tableName` is a no-op on the catalog: the
checks before the name pass (the table exists, and neither the table name nor the index name
is reserved), and the name is an index, whatever its table, terms, filter or uniqueness.
A table or a view of the name stays an error. -/
def createIndexKept (catalog : Catalog) (name tableName : Identifier) : Bool :=
  (catalog.findTable tableName).isSome && !reservedName tableName && !reservedName name &&
    match catalog.find name with
    | some (_, { entry := .index _, .. }) => true
    | some (_, { entry := .table _, .. }) | some (_, { entry := .view _, .. })
    | some (_, { entry := .trigger _, .. }) | none => false

/-- Resolve {lit}`CREATE TABLE`, with the clause {lit}`IF NOT EXISTS` when {lit}`ifNotExists`:
the no-op of {name}`createTableKept`, else {name}`resolveCreateTable`. -/
def resolveCreateTableIf (context : ResolveContext) (catalog : Catalog) (name : Identifier)
    (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (ifNotExists : Bool) : StatementResolution :=
  if ifNotExists && createTableKept catalog name then .ok (.drop [], catalog.drop [])
  else resolveCreateTable context catalog name columns constraints options

/-- Resolve {lit}`CREATE INDEX`, with the clause {lit}`IF NOT EXISTS` when {lit}`ifNotExists`:
the no-op of {name}`createIndexKept`, else {name}`resolveCreateIndex`. -/
def resolveCreateIndexIf (context : ResolveContext) (catalog : Catalog) (name : Identifier) (unique : Bool)
    (tableName : Identifier) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr)
    (ifNotExists : Bool) : StatementResolution :=
  if ifNotExists && createIndexKept catalog name tableName then .ok (.drop [], catalog.drop [])
  else resolveCreateIndex context catalog name unique tableName terms filter

end Belay.Sqlite.Model
