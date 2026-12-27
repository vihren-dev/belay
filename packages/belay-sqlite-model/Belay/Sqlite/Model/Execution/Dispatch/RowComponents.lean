module

public import Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import Belay.Sqlite.Model.Catalog.Exec
import Belay.Sqlite.Model.Bags.Exec
import Belay.Sqlite.Model.Query.Exec

public section

set_option doc.verso true

/-! Keep correlated table replacements together and combine independent
components without expanding them. Reconstruct only from current, disjoint
images so that a stale assignment cannot silently overwrite a newer table. -/

namespace Belay.Sqlite.Model

deriving instance DecidableEq for RowLocation

/-- A replacement names a physical table and its expected old rows.
Use the current rows on both sides to check a witness without changing it. -/
structure LayoutChange where
  /-- One live, saved or durable table. -/
  location : RowLocation
  /-- The rows the witness must contain. -/
  before : List Row
  /-- All rows at the same location in the new assignment. -/
  after : List Row
  deriving DecidableEq

/-- Simultaneous changes in one alternative. An empty list leaves the system intact. -/
abbrev LayoutAssignment := List LayoutChange

/-- A physical address uses SQLite name folding. For example, two
capitalizations of the same table in MAIN have the same address. -/
def RowLocation.address (loc : RowLocation) := (loc.image, loc.name.folded)

/-- Match an image and a catalog name with SQLite identifier equality.
For example, the same name in two private schemas denotes distinct locations. -/
def RowLocation.matchesTable (loc : RowLocation) (image : RowImage) (name : Identifier) : Bool :=
  decide (loc.address = (image, name.folded))

/-- Read the current image before installing any change. A missing
snapshot or a closed handle invalidates the entire assignment. -/
def RowLocation.read (loc : RowLocation) (s : SqliteSystem) : Option (List Row) := do
  let db ← match loc.image with
    | .file path => s.committed path
    | .live id slot => do (← s.handles.lookup id).session.state.database.get slot
    | .saved id slot => do (← (← s.handles.lookup id).session.state.snapshot).get slot
  let (pos, _) ← db.catalog.findTable loc.name
  return (← db.table pos).rows

namespace LayoutAssignment

/-- A replacement function allows each image to be visited in its own
storage order, independently of the order of the components. -/
abbrev Lookup := RowImage → Identifier → Option (List Row)

/-- Read one patch by image and name. An absent patch preserves the old rows. -/
def lookup (xs : LayoutAssignment) : Lookup := fun image name =>
  (xs.find? fun x => x.location.matchesTable image name).map LayoutChange.after

/-- Preserve the catalog, row counts of untouched tables and the sequence table. -/
def database (f : Lookup) (image : RowImage) (db : Database) : Database :=
  { db with rows := db.rows.mapIdx fun i rows =>
    match db.catalog[i]? with
    | none => rows
    | some obj => (f image obj.name).getD rows }

/-- Update all slots in attachment order, retaining the attachment identities. -/
def schemas (f : Lookup) (image : SchemaId → RowImage) (db : Schemas Database) : Schemas Database :=
  db.mapWithId fun slot => database f (image slot)

/-- Install row changes in one pass. Preserve connection and file order
even when an assignment affects two handles on the same file. -/
def install (f : Lookup) (s : SqliteSystem) : SqliteSystem :=
  { files := s.files.map fun (path, db) => (path, database f (.file path) db)
    handles := s.handles.map fun (id, h) =>
      let state := h.session.state
      let updated := { state with
        database := schemas f (.live id) state.database
        snapshot := state.snapshot.map (schemas f (.saved id)) }
      (id, { h with session := { h.session with state := updated } }) }

/-- Reject missing tables and stale rows before applying any changes.
Use this operation with disjoint locations, as certified by the component domain. -/
def rebuild (xs : LayoutAssignment) (s : SqliteSystem) : Option SqliteSystem :=
  if (xs.map (·.location.address)).Nodup ∧ xs.all (fun x => x.location.read s == some x.before)
  then some (if xs.all (fun x => x.before == x.after) then s else install (lookup xs) s) else none

end LayoutAssignment

/-- A component can choose an ordering for shared copies or one of a
finite set of joint layouts. Use a single joint component when two tables
must agree and their choices cannot vary independently. -/
inductive SqliteComponent where
  /-- A residual assignment with its free occurrences and pinned payloads. -/
  | permutation (group : RowGroup)
  /-- Each alternative covers exactly the same locations. -/
  | alternatives (choices : List LayoutAssignment)

/-- Replace all images of one assignment together when a point probe
selects a new witness. Use the same reconstruction as full expansion
so a changed table cannot move a handle or file in the system. -/
def RowGroup.patchTo (g : RowGroup) (pinned : RowAssignment) : LayoutAssignment :=
  g.locations.map fun loc => ⟨loc, g.assignment.witness, pinned.witness⟩

/-- Construct a joint patch for one order of a shared group. The caller
must establish that the payloads permute the residual pool. -/
def RowGroup.layout (g : RowGroup) (pool : List (List Value)) : LayoutAssignment :=
  let before := g.assignment.witness
  let after := RowAssignment.witness { g.assignment with pool }
  g.locations.map fun loc => ⟨loc, before, after⟩

namespace SqliteComponent

/-- Select the witness. The first joint alternative must match the stored
rows. Use an empty candidate for the system with no pending choices. -/
def sample : SqliteComponent → Option LayoutAssignment
  | .permutation g => some (g.layout g.assignment.pool)
  | .alternatives xs => xs.head?

/-- Return a complete listing only if the occurrence expansion fits.
For example, six attempts suffice for three distinct rows. A refusal
leaves the permitted orders unchanged. -/
def listWithin (budget : Nat) : SqliteComponent → Option (List LayoutAssignment)
  | .permutation g =>
    let n := g.assignment.pool.length
    if Resolved.selectionUnits budget n n > 0 then
      let p := Bags.collectOrders g.assignment.pool budget
      if p.reason = .exhausted then some (p.evidence.eraseDups.map g.layout) else none
    else none
  | .alternatives xs => if xs.length ≤ budget then some xs else none

/-- Decide membership of an entire patch if the domain fits the budget.
Compare the exact changes, including their order and the expected old rows.
For example, a reordered patch can have the same effect but fail membership. -/
def tryValidate (c : SqliteComponent) (budget : Nat) (a : LayoutAssignment) : Option Bool := do
  let choices ← c.listWithin budget
  return decide (a ∈ choices)

/-- Keep each whole assignment accepted by the evidence test. For
example, two rows with the same age can give different assignments.
An empty list excludes all choices. Refusal leaves the question open. -/
def tryRestrict (c : SqliteComponent) (budget : Nat) (accept : LayoutAssignment → Bool) :
    Option (List LayoutAssignment) :=
  (c.listWithin budget).map (·.filter accept)

/-- Pair each observation with the complete assignment that produced it.
Equal projections can have several residual assignments. Use the identity
view to see the full patch. Refuse when the listing exceeds the budget. -/
def tryObserve {α : Type} (c : SqliteComponent) (budget : Nat) (view : LayoutAssignment → α) :
    Option (List (α × LayoutAssignment)) :=
  (c.listWithin budget).map fun xs => xs.map fun a => (view a, a)

/-- Compute a total edit on every permitted joint assignment when the
listing fits. SQL callers must establish the edit's applicability and
check each new witness before installing it. -/
def tryTransform (c : SqliteComponent) (budget : Nat) (edit : LayoutAssignment → LayoutAssignment) :
    Option (List LayoutAssignment) :=
  (c.listWithin budget).map (·.map edit)

end SqliteComponent

namespace LayoutAssignment

/-- List the whole product only when it fits. Each subsequent factor
receives the remaining capacity per preceding alternative. An empty
component invalidates a candidate. Use an empty list of components for
one concrete system. -/
def combinations : List SqliteComponent → Nat → Option (List LayoutAssignment)
  | [], budget => if budget == 0 then none else some [[]]
  | c :: cs, budget => do
    let options ← c.listWithin budget
    guard (!options.isEmpty)
    let rest ← combinations cs (budget / options.length)
    return options.flatMap fun x => rest.map (x ++ ·)

/-- Reconstruct all combinations or refuse the entire expansion. For
example, two three-row permutations need 36 complete alternatives. -/
def expand (cs : List SqliteComponent) (s : SqliteSystem) (budget : Nat) :
    Option (List SqliteSystem) := do
  let choices ← combinations cs budget
  choices.mapM (·.rebuild s)

end LayoutAssignment

end Belay.Sqlite.Model
