module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.Schemas
public import Belay.Sqlite.Model.Catalog.TriggerOrder

public section

set_option doc.verso true

/-! TEMP trigger bindings belong to one connection. SQLite can encounter
a trigger before the TEMP table that will later shadow its target. -/

namespace Belay.Sqlite.Model

/-- Only bound triggers have a target. Hash order also records unrelated
triggers, since each insertion can change traversal. -/
structure TriggerBindings where
  /-- Order of the loaded TEMP triggers. -/
  order : TriggerOrder := TriggerOrder.empty
  /-- Bound slots by trigger name, excluding orphans. -/
  targets : List (Identifier × SchemaId) := []
  deriving Repr, DecidableEq

namespace TriggerBindings

/-- Look up a binding by the name of the trigger, with SQLite case folding. -/
def target (bindings : TriggerBindings) (name : Identifier) : Option SchemaId :=
  (bindings.targets.find? (fun pair => pair.1.sameName name)).map Prod.snd

/-- Order before filtering for event, time and target. -/
def firingOrder (bindings : TriggerBindings) : List Identifier := bindings.order.firingOrder

/-- Remove a dropped trigger, including any binding it held. -/
def erase (bindings : TriggerBindings) (name : Identifier) : TriggerBindings :=
  ⟨bindings.order.erase name, bindings.targets.filter (fun pair => !pair.1.sameName name)⟩

/-- Install the binding determined at CREATE or reload. Preserve it until
the next reload even when a new table shadows its name. -/
def insert (bindings : TriggerBindings) (name : Identifier) (slot : SchemaId) : TriggerBindings :=
  ⟨bindings.order.insert name, (name, slot) :: bindings.targets⟩

/-- A TEMP trigger can name an explicit schema. Otherwise SQLite searches
TEMP as loaded so far, then the persistent catalog. A lookup miss during
reload leaves the definition dormant. -/
def locate (catalogs : Schemas Catalog) (trigger : CatalogTrigger) : Option SchemaId := do
  let slot ← match trigger.targetSchema with
    | some name => catalogs.named name
    | none => some (if (catalogs.temp.findTable trigger.table).isSome ||
        (catalogs.temp.findView trigger.table).isSome then .temp else .main)
  let catalog ← catalogs.get slot
  guard (catalog.findTable trigger.table).isSome
  return slot

/-- Rebuild the TEMP trigger hash from catalog row order. A trigger sees
only earlier TEMP rows but the whole loaded persistent database. -/
def reload (catalogs : Schemas Catalog) : TriggerBindings :=
  catalogs.temp.zipIdx.foldl (fun (bindings : TriggerBindings) (object, index) =>
    match object.entry with
    | .trigger trigger =>
      match (catalogs.replace .temp (catalogs.temp.take index)).bind (locate · trigger) with
      | some slot => bindings.insert object.name slot
      | none => bindings
    | _ => bindings) {}

end TriggerBindings
end Belay.Sqlite.Model
