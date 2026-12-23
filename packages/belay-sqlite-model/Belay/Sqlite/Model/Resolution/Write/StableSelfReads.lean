module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.QueryBody
import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Whether the catalog has a trigger on the table at the position. -/
def Catalog.triggersOn (catalog : Catalog) (table : Nat) : Bool :=
  catalog.any fun object => match object.entry with
    | .trigger trigger => (catalog.findTable trigger.table).any (·.1 == table)
    | .table _ | .view _ | .index _ => false

/-- Whether a row expression uses only total operations on cells, constants and parameters.
The check visits every node. In particular it excludes nested queries and function calls. -/
def Resolved.Expr.simpleRead (value : Resolved.Expr) : Bool :=
  !value.any fun
    | .column _ | .literal _ | .parameter _ | .compare .. | .and .. | .or .. | .not _ | .isNull ..
    | .arithmetic .. | .cast .. | .coalesce .. | .inList .. => false
    | .exists .. | .inQuery .. | .subquery _ | .counter _ | .now _ | .date .. | .scalar .. | .json ..
    | .aggregateValue _ => true

/-- Whether a query reads none of the changed positions of its single table. The first
{name}`Resolved.Query.outer` cells belong to the enclosing row. For example, with three
outer cells, position four reads column one of the source. -/
def Resolved.Query.readsUnchanged (query : Resolved.Query) (changed : List Nat) : Bool :=
  query.expressions.all fun value =>
    changed.all fun index => !value.readsColumn (query.outer + index)

/-- Whether the only subquery of an update reads the target through membership in a
single projection. Neither the order of the rows nor the first row matters for {lit}`IN`.
The equality with {name}`Resolved.Query.simple` excludes windows, joins and grouping. -/
def Resolved.Query.stableUpdateRead (query : Resolved.Query) (position : Nat) (changed : List Nat)
    (filter : Option Resolved.Expr) : Bool :=
  let base := Resolved.Query.simple [.first position] query.filter query.columns query.names
  query.readsUnchanged changed && query.expressions.all (·.simpleRead) &&
    (filter matches some (.inQuery _ 0 ..)) && (query.columns matches [.scalar _]) &&
    query == { base with outer := query.outer }

/-- Whether the resolved write can use the database before the update for its single
self-read. Require a top-level update of ordinary columns with no change of identity,
trigger or foreign-key action. For example, {lit}`UPDATE t SET e=e+1 WHERE a IN (SELECT a FROM t)`
can read the unchanged column {lit}`a`. A failure to resolve the write leaves the original
restriction in place. -/
def stableUpdateRead (catalog : Catalog) (name : Identifier) (scope : Scope) (position : Nat)
    (table : CatalogTable) (written : StatementResolution) : Bool :=
  if let .ok (.update target assignments filter _ [query] none, _) := written then
    let assigned := assignments.map Prod.fst
    let changed := table.changedColumns assigned
    target == position && !scope.any (·.trigger) && !table.withoutRowid &&
      !table.primaryKey.any changed.contains && !table.rowidAlias.any changed.contains &&
      !catalog.triggersOn position && updateLevel catalog.foreignKeyLinks position name table changed == 0 &&
      query.stableUpdateRead position changed filter
  else false

end Belay.Sqlite.Model
