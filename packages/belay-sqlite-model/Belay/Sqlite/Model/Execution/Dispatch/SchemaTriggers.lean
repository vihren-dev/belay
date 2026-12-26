module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Connection-local TEMP trigger bindings and their lifetime across DDL. -/

namespace Belay.Sqlite.Model

/-- Preparation may grow the TEMP hash even when no permanent trigger
is installed. The transient RETURNING entry does not survive preparation. -/
def SchemaConnection.bindings (c : SchemaConnection) (s : Syntax.Statement) : TriggerBindings :=
  let b := match c.state.triggers with
    | some existing => existing
    | none => TriggerBindings.reload (c.state.database.map Database.catalog)
  match s with
  | .insert _ _ _ _ _ cols .. | .insertSelect _ _ _ _ _ cols .. |
    .update _ _ _ cols .. | .delete _ _ cols .. =>
    if cols.isEmpty then b else { b with order := b.order.returning }
  | .select .. | .begin .. | .commit | .rollback | .pragma .. | .createTableAs .. | .createTable .. | .createView ..
  | .createIndex .. | .createTrigger .. | .dropIndex .. | .dropView .. | .dropTable ..
  | .dropTrigger .. | .renameTable .. | .renameColumn .. | .addColumn .. | .dropColumn .. => b

/-- A successful DROP TABLE also removes TEMP triggers bound to that
table, even if the table lives in MAIN. An orphan or a trigger of a
same-named table in the other schema survives. -/
def TriggerBindings.onTable (bindings : TriggerBindings) (temp : Catalog)
    (slot : SchemaId) (table : Identifier) : List Identifier :=
  temp.filterMap fun object => match object.entry with
    | .trigger trigger =>
      if bindings.target object.name == some slot && trigger.table.sameName table then some object.name else none
    | .table _ | .view _ | .index _ => none

/-- Remove only a trigger. Locate the position afresh after every deletion. -/
def Database.eraseTrigger (temp : Database) (name : Identifier) : Database :=
  match temp.catalog.findTrigger name with
  | some (position, _) => temp.drop [position]
  | none => temp

/-- Update private state and bindings together. A local DROP can remove
more than one trigger, in which case every later position may have moved. -/
def SchemaConnection.eraseTriggers (c : SchemaConnection) (bindings : TriggerBindings)
    (names : List Identifier) : SchemaConnection :=
  let images := c.state.database
  let temp := names.foldl Database.eraseTrigger images.temp
  let database := (images.replace .temp temp).getD images
  { c with state := { c.state with database, triggers := some (names.foldl TriggerBindings.erase bindings) } }

/-- Publish rewritten TEMP definitions only when the edit preserves
the catalog outline and respects the same limits as the local rewrite. -/
def SchemaConnection.installPrivate (c : SchemaConnection) (profile : Profile)
    (changed : Option Catalog) : Option SchemaConnection :=
  match changed with
  | none => some c
  | some catalog =>
    let images := c.state.database
    if images.temp.catalog.sameOutline catalog && catalog.supported profile.limits then
      match images.replace .temp (images.temp.renameWithSequence catalog) with
      | none => none
      | some database => some { c with state := { c.state with database } }
    else none

/-- Conditional no-ops resolve to an empty drop. Only a nonempty edit
can invalidate bindings when SQLite rolls back the transaction. -/
def Resolved.Statement.changesSchema : Resolved.Statement → Bool
  | .createTableAs .. | .createTable .. | .createIndex .. | .createView .. | .createTrigger .. | .drop (_ :: _) _
  | .addColumn .. | .dropColumn .. | .rewrite .. => true
  | .drop [] _ | .begin | .rollback | .commit | .prepareError .. | .setting .. | .query ..
  | .insert .. | .insertSelect .. | .upsert .. | .update .. | .delete .. => false

/-- Keep connection-local bindings on ordinary writes and shadow creation.
ALTER and rollback of DDL invalidate cached bindings. Only committed statement
effects can create or destroy a trigger. -/
def SchemaConnection.rebind (c : SchemaConnection) (before : Schemas Database) (slot : SchemaId)
    (bindings : TriggerBindings) (statement : Resolved.Statement) (success rolledBack : Bool) : SchemaConnection :=
  let changed := c.state.schemaChanged || (success && statement.changesSchema)
  let current : SchemaConnection := { c with state := { c.state with schemaChanged := c.state.snapshot.isSome && changed } }
  let remember (b : Option TriggerBindings) := { current with state := { current.state with triggers := b } }
  if rolledBack then remember (if c.state.schemaChanged then none else some bindings)
  else if !success then remember (some bindings)
  else match statement with
  | .rewrite _ | .addColumn .. | .dropColumn .. => remember none
  | .createTrigger _ name trigger =>
    if slot == .temp then
      match TriggerBindings.locate (before.map Database.catalog) trigger with
      | some owner => remember (some (bindings.insert name owner))
      | none => remember none
    else remember (some bindings)
  | .drop (position :: _) _ =>
    match (before.get slot).bind (·.catalog[position]?) with
    | some { name, entry := .table _ } =>
      current.eraseTriggers bindings (bindings.onTable before.temp.catalog slot name)
    | some { name, entry := .trigger _ } =>
      remember (some (if slot == .temp then bindings.erase name else bindings))
    | some { entry := .view _, .. } | some { entry := .index _, .. } | none => remember (some bindings)
  | .drop [] _ | .createTableAs .. | .createTable .. | .createIndex .. | .createView .. | .begin | .rollback | .commit
  | .prepareError .. | .setting .. | .query .. | .insert .. | .insertSelect .. | .upsert ..
  | .update .. | .delete .. => remember (some bindings)

end Belay.Sqlite.Model
