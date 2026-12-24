module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Ownership
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Read-side lookup for a whole statement including its indexed queries. -/

namespace Belay.Sqlite.Model

/-- Written name of a live slot. A missing attachment has no name. -/
def Schemas.slotName (catalogs : Schemas Catalog) : SchemaId → Option Identifier
  | .main => some Schemas.mainName
  | .temp => some Schemas.tempName
  | .attached i => (catalogs.attached.find? fun a => a.slot == i).map (·.name)

/-- Every slot in attachment order, independent of the order of name search. -/
def Schemas.slots (catalogs : Schemas α) : List (SchemaId × α) :=
  [(.main, catalogs.main), (.temp, catalogs.temp)] ++ catalogs.attached.map fun a => (.attached a.slot, a.value)

/-- The physical inputs of a query. Positions in this list are evaluator
operands only. They never identify objects for lookup or mutation. -/
def scanLayout (catalogs : Schemas Catalog) : List ObjectRef :=
  catalogs.slots.flatMap fun (slot, catalog) => catalog.zipIdx.filterMap fun (object, position) =>
    match object.entry with
    | .table _ => some ⟨.current slot, position⟩
    | .index _ | .view _ | .trigger _ => none

/-- One read environment shared by the statement and all its subqueries.
Without a family the input is a single catalog with its original positions.
An expanded view retains its identity when its output columns are refreshed. -/
structure ReadEnvironment where
  /-- Fixed owner of a persistent trigger body. TEMP programs use dynamic lookup. -/
  fixed : Option SchemaId := none
  /-- Connection-local bindings of TEMP triggers. -/
  triggers : Option TriggerBindings := none
  /-- Absent for the local resolution rules. -/
  catalogs : Option (Schemas Catalog) := none
  /-- The destination catalog retains its own positions at the front
  of the scan frame. This preserves the local self-read test. -/
  focus : Option SchemaId := none
  /-- The additional tables after the local catalog. -/
  inputs : List ObjectRef := []
  /-- Stored view roots indexed by their query number after copying. -/
  views : List (Nat × ObjectRef) := []

/-- Construct the read side independently of the write target. -/
def ReadEnvironment.ofCatalogs (catalogs : Schemas Catalog) : ReadEnvironment :=
  { catalogs := some catalogs, inputs := scanLayout catalogs }

/-- A write uses local positions for its target slot. All other slots
start after that catalog, so an equal position cannot alias the target. -/
def ReadEnvironment.forWrite (catalogs : Schemas Catalog) (slot : SchemaId) : ReadEnvironment :=
  { catalogs := some catalogs, focus := some slot,
    inputs := (scanLayout catalogs).filter (·.origin != .current slot) }

/-- Translate the resolved identity to a scan operand, never the reverse. -/
def ReadEnvironment.operand (env : ReadEnvironment) (slot : SchemaId) (position : Nat) : Option Nat := do
  if env.focus == some slot then return position
  let index := env.inputs.idxOf ⟨.current slot, position⟩
  guard (index < env.inputs.length)
  let base := (env.focus.bind fun owner => env.catalogs.bind (·.get owner)).getD []
  return base.length + index

/-- Which current catalog supplies a named source. Unqualified lookup
is dynamic unless a persistent definition has already pinned the source. -/
def ReadEnvironment.lookup (env : ReadEnvironment) (localCatalog : Catalog)
    (source : Syntax.TableReference) : Option (SchemaId × Catalog) := do
  match env.catalogs with
  | none =>
    guard source.schema.isNone
    return (.main, localCatalog)
  | some catalogs =>
    let slot ← match env.fixed with
      | none => tableOwner catalogs source
      | some owner => do
        guard (source.schema.all fun name => catalogs.named name == some owner)
        pure owner
    return (slot, ← catalogs.get slot)

/-- The name by which a three-part column can select the given slot.
The caller supplies a live slot obtained from this environment. -/
def ReadEnvironment.name (env : ReadEnvironment) (slot : SchemaId) : Identifier :=
  (env.catalogs.bind (·.slotName slot)).getD Schemas.mainName

/-- Retain the identity of a stored view when its body is compiled as a
derived query. Ordinary subqueries and CTEs have no catalog identity. -/
def ReadEnvironment.expanded (env : ReadEnvironment) (index : Nat) (source : ScopeSource) : ScopeSource :=
  match env.views.lookup index with
  | none => source
  | some ref =>
    let slot := match ref.origin with | .initial s | .current s => s
    { source with
      role := .storedView, schema := slot, schemaName := env.name slot,
      catalogPosition := some ref.position, initial := ref.origin == .initial slot }

end Belay.Sqlite.Model
