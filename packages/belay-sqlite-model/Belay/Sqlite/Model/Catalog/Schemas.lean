module

public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! One family of catalogs, databases or access modes per connection. -/

namespace Belay.Sqlite.Model

/-- One named slot after MAIN and TEMP. The name belongs to the connection,
so two connections can use different names for the same file. -/
structure Attachment (α : Type) where
  /-- A connection-local slot number, independent of list order. -/
  slot : Nat
  /-- The spelling supplied by the caller. -/
  name : Identifier
  /-- The payload, for example the database in this slot. -/
  value : α
  deriving Repr, DecidableEq

/-- Values indexed by the open schemas. Use {lit}`Schemas.pair` without
attachments. The private constructor keeps slots and names unambiguous. -/
structure Schemas (α : Type) where
  private mk ::
  /-- The value for MAIN. -/
  main : α
  /-- The value for TEMP, including when its catalog is empty. -/
  temp : α
  /-- Further opens in attachment order. -/
  attached : List (Attachment α)
  deriving Repr, DecidableEq

namespace Schemas

/-- The reserved name of the database opened with the connection. -/
def mainName : Identifier := name! "main"

/-- The reserved name of the connection-private database. -/
def tempName : Identifier := name! "temp"

/-- A family with just MAIN and TEMP. For example, {lit}`pair 1 2` assigns 2 to TEMP. -/
def pair (main temp : α) : Schemas α := ⟨main, temp, []⟩

/-- Resolve an explicit schema name, ignoring ASCII case. An unknown name
gives none. For example, {lit}`TEMP` selects the private slot. -/
def named (s : Schemas α) (name : Identifier) : Option SchemaId :=
  if name.sameName mainName then some .main
  else if name.sameName tempName then some .temp
  else (s.attached.find? fun a => name.sameName a.name).map fun a => .attached a.slot

/-- Read one slot. Only an absent attachment can give none. -/
def get (s : Schemas α) : SchemaId → Option α
  | .main => some s.main
  | .temp => some s.temp
  | .attached i => (s.attached.find? fun a => a.slot == i).map (·.value)

/-- Extend a family with a named value. Reject an occupied slot or a name
already in use, including MAIN and TEMP. This constructs data only. -/
def extend (s : Schemas α) (a : Attachment α) : Option (Schemas α) :=
  if (s.named a.name).isSome || (s.get (.attached a.slot)).isSome then none
  else some { s with attached := s.attached ++ [a] }

/-- Change the payload of each slot, preserving identities, names and order.
For example, project the catalog of every database. -/
def map (f : α → β) (s : Schemas α) : Schemas β :=
  ⟨f s.main, f s.temp, s.attached.map fun a => ⟨a.slot, a.name, f a.value⟩⟩

/-- Replace one live value. A missing attachment gives none and cannot create
a new slot. For a known slot such as MAIN, the result always exists. -/
def replace (s : Schemas α) (id : SchemaId) (value : α) : Option (Schemas α) :=
  match id with
  | .main => some { s with main := value }
  | .temp => some { s with temp := value }
  | .attached i =>
    if (s.get id).isSome then
      some { s with attached := s.attached.map fun a =>
        { a with value := if a.slot == i then value else a.value } }
    else none

/-- Change only the mandatory MAIN slot. -/
def setMain (s : Schemas α) (value : α) : Schemas α := { s with main := value }

/-- Change only the mandatory TEMP slot. -/
def setTemp (s : Schemas α) (value : α) : Schemas α := { s with temp := value }

/-- Transform each payload using its {name}`SchemaId`. Keep attachment
names, slot numbers and order so the same references still work. For
example, update the rows of a table in TEMP independently of a table
with the same name in MAIN. Use {name}`Schemas.map` when the update
ignores the slot. -/
def mapWithId (f : SchemaId → α → β) (s : Schemas α) : Schemas β :=
  ⟨f .main s.main, f .temp s.temp, s.attached.map fun a =>
    ⟨a.slot, a.name, f (.attached a.slot) a.value⟩⟩

/-- A family satisfies this predicate exactly when its attachment slot
numbers are pairwise distinct. This makes an attachment lookup identify
one entry for replacement. Zero or one attachment always qualifies.
For example, use {name}`Schemas.pair` for MAIN and TEMP alone. This
predicate concerns slot numbers only, so equal names are allowed. -/
def ValidSlots (s : Schemas α) : Prop := (s.attached.map (·.slot)).Nodup

end Schemas
end Belay.Sqlite.Model
