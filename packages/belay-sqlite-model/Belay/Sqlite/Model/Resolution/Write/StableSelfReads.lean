module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.QueryBody
import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The slot and local position identify the trigger independently of
the schema of its firing table. -/
structure TriggerSource where
  /-- The slot that stores the trigger definition. -/
  owner : SchemaId
  /-- The position in the owner's catalog. -/
  position : Nat
  /-- The definition as written. -/
  definition : CatalogTrigger
  deriving Repr, DecidableEq

/-- Use the connection bindings when available. A fresh session loads its
TEMP definitions in catalog order. -/
def ReadEnvironment.bindings (env : ReadEnvironment) : TriggerBindings :=
  match env.triggers with
  | some bindings => bindings
  | none => (env.catalogs.map TriggerBindings.reload).getD {}

/-- Triggers bound to this table, in firing order before filtering on the
event and time. A TEMP trigger on MAIN precedes MAIN's own triggers. A
later TEMP table of the same name does not change an existing binding. -/
def Catalog.boundTriggers (catalog : Catalog) (table : Nat) (env : ReadEnvironment := {}) :
    List TriggerSource :=
  let slot := env.focus.getD .main
  let bindings := env.bindings
  let here := catalog.zipIdx.reverse.filterMap fun (object, position) => do
    let .trigger trigger := object.entry | none
    guard (slot != .temp || bindings.target object.name == some slot)
    guard ((catalog.findTable trigger.table).any (·.1 == table))
    return { owner := slot, position, definition := trigger : TriggerSource }
  match env.catalogs with
  | none => here
  | some catalogs =>
    if slot == .temp then here else
    let foreign := bindings.firingOrder.filterMap fun name => do
      guard (bindings.target name == some slot)
      let (position, trigger) ← catalogs.temp.findTrigger name
      guard ((catalog.findTable trigger.table).any (·.1 == table))
      return { owner := .temp, position, definition := trigger : TriggerSource }
    foreign ++ here

/-- Whether a trigger can modify data during a write of this table. -/
def Catalog.triggersOn (catalog : Catalog) (table : Nat) (env : ReadEnvironment := {}) : Bool :=
  !(catalog.boundTriggers table env).isEmpty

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

/-- Whether the only subquery of an update reads the target through {lit}`IN` or
{lit}`EXISTS` with a single projection. Both tests ignore the order of the rows.
For example, {lit}`EXISTS(SELECT 1 FROM t WHERE t.a < x.a)` can test an unchanged key.
The equality with {name}`Resolved.Query.simple` excludes windows, joins and grouping. -/
def Resolved.Query.stableUpdateRead (query : Resolved.Query) (position : Nat) (changed : List Nat)
    (filter : Option Resolved.Expr) : Bool :=
  let base := Resolved.Query.simple [.first position] query.filter query.columns query.names
  query.readsUnchanged changed && query.expressions.all (·.simpleRead) &&
    (filter matches some (.inQuery _ 0 ..) | some (.exists 0)) &&
    (query.columns matches [.scalar _]) &&
    query == { base with outer := query.outer }

/-- Whether a node needs something other than arithmetic on the count, literals
or bound parameters. Use {name}`Resolved.Expr.any` to check a whole result expression. -/
def Resolved.Expr.outsideCount : Resolved.Expr → Bool
  | .aggregateValue 0 | .literal _ | .parameter _ | .arithmetic .. => false
  | .aggregateValue (_ + 1) | .column _ | .compare .. | .and .. | .or .. | .not _ | .isNull ..
  | .cast .. | .coalesce .. | .inList .. | .exists .. | .inQuery .. | .subquery _
  | .counter _ | .now _ | .date .. | .scalar .. | .json .. => true

/-- Whether a single group returns {lit}`COUNT(*)` or arithmetic on that count.
A bare count is an aggregate output. In {lit}`COUNT(*)+2` a scalar reads the count
from aggregate slot zero. Neither expression can select a particular input row.
The optional filter can compare unchanged source cells with the fixed outer row.
SQLite also accepts grouped counts. The model keeps {lit}`subquery-reads-target`
for those queries because the scalar can depend on which group comes first. -/
def Resolved.Query.stableCount (query : Resolved.Query) (position : Nat) (changed : List Nat) : Bool :=
  let base := Resolved.Query.simple [.first position] query.filter query.columns query.names
  query.readsUnchanged changed && query.filter.all (·.simpleRead) &&
    query == { base with outer := query.outer, aggregate := true, aggregates := query.aggregates } &&
    match query.columns, query.aggregates with
    | [.aggregate .countRows], [] => true
    | [.scalar value], [.countRows] => !value.any Resolved.Expr.outsideCount
    | _, _ => false

/-- Whether the resolved write can use the database before the update for its single
self-read. Require a top-level update of ordinary columns with no change of identity,
trigger or foreign-key action. For example, {lit}`UPDATE t SET e=e+1 WHERE a IN (SELECT a FROM t)`
can read the unchanged column {lit}`a`. A scalar assignment may also use {name}`Resolved.Query.stableCount`.
A failure to resolve the write leaves the original restriction in place. -/
def stableUpdateRead (catalog : Catalog) (name : Identifier) (scope : Scope) (position : Nat)
    (table : CatalogTable) (written : StatementResolution) (env : ReadEnvironment := {}) : Bool :=
  if let .ok (.update target assignments filter _ [query] none, _) := written then
    let assigned := assignments.map Prod.fst
    let changed := table.changedColumns assigned
    target == position && !scope.any (·.trigger) && !table.withoutRowid &&
      !table.primaryKey.any changed.contains && !table.rowidAlias.any changed.contains &&
      !catalog.triggersOn position env && updateLevel catalog.foreignKeyLinks position name table changed == 0 &&
      (query.stableUpdateRead position changed filter ||
        (assignments.any (fun pair => pair.2.any (· matches .subquery 0)) && query.stableCount position changed))
  else false

end Belay.Sqlite.Model
