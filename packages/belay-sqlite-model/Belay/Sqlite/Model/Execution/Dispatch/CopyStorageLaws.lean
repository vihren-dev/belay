module

public import Belay.Sqlite.Model.Execution.Dispatch.DelayedLayoutLaws
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.MirrorCopyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws

public section

set_option doc.verso true

/-! Storage obligations for exchanging the witness of a fresh MAIN copy. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- No object in this catalog, including an index or trigger, has the
given folded name. For example, an empty database admits any name. -/
def Database.FreshCopyName (db : Database) (name : Identifier) : Prop :=
  ∀ obj ∈ db.catalog, obj.name.folded ≠ name.folded

/-- When all locations have one name and the given image carries
that name, the group's layout replaces just that folded name in
that image. Proof sketch: each change carries identical rows. -/
private theorem RowGroup.copy_lookup (g : RowGroup) (pool : List (List Value))
    (name : Identifier) (image : RowImage)
    (names : ∀ l ∈ g.locations, l.name = name)
    (hit : ⟨image, name⟩ ∈ g.locations) :
    lookup (g.layout pool) image = fun n =>
      if n.folded = name.folded then some (RowAssignment.witness {g.assignment with pool}) else none :=
  repeated g.locations name names _ _ image hit

/-- Replacing one folded name in a database where the name was
fresh updates only the rows of the new object. The name must
differ
from the sequence table's name. Proof sketch: the user table comes
first and the optional sequence table follows it. Compare each row
position, splitting at the original catalog length. -/
private theorem LayoutAssignment.database_copy
    (db : Database) (name : Identifier) (shape : CatalogTable)
    (fresh : db.FreshCopyName name)
    (reserved : Catalog.sequenceName.folded ≠ name.folded)
    (before after : List Row) (f : Lookup) (image : RowImage)
    (values : f image = fun n => if n.folded = name.folded then some after else none) :
    let created := db.createTableWithSequence name shape
    database f image (created.setRows db.catalog.length before) =
      created.setRows db.catalog.length after := by
  intro created
  have shapeEq : ∃ tail : Catalog, created.catalog =
      db.catalog ++ ({name, entry := .table shape} :: tail) ∧
      ∀ o ∈ tail, o.name.folded ≠ name.folded := by
    unfold created
    simp only [Database.createTableWithSequence_eq]
    split
    · exact ⟨[{name := Catalog.sequenceName, entry := .table Catalog.sequenceTable}],
        by simp [Database.createTable_eq, Catalog.createTable_eq], by simpa using reserved⟩
    · exact ⟨[], by simp [Database.createTable_eq, Catalog.createTable_eq], by simp⟩
  obtain ⟨tail, cat, last⟩ := shapeEq
  simp only [database, Database.setRows_eq, values]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_set]
  by_cases same : db.catalog.length = i
  · subst i
    simp [cat]
  · have other : ∀ o, created.catalog[i]? = some o → o.name.folded ≠ name.folded := by
      intro o hit
      rw [cat] at hit
      by_cases lt : i < db.catalog.length
      · rw [List.getElem?_append_left lt] at hit
        exact fresh o (List.mem_of_getElem? hit)
      · rw [List.getElem?_append_right (by omega), show i - db.catalog.length =
            (i - db.catalog.length - 1) + 1 by omega, List.getElem?_cons_succ] at hit
        exact last o (List.mem_of_getElem? hit)
    cases h : created.catalog[i]? with
    | none => simp [same]
    | some obj => simp [same, other obj h]

namespace RowGroup

/-- Attachment numbers identify slots uniquely. The name is fresh
in each slot addressed by this group. A name already present in an
unrelated slot imposes no restriction. -/
def FreshSlots (g : RowGroup) (name : Identifier) (img : SchemaId → RowImage)
    (dbs : Schemas Database) : Prop :=
  dbs.ValidSlots ∧ ∀ slot db, dbs.get slot = some db →
    ⟨img slot, name⟩ ∈ g.locations → db.FreshCopyName name

/-- For the given group, name and handle ID, {name}`FreshSlots` holds
on the live schema family and on every saved snapshot for that handle.
For example a handle without a transaction has no saved slots to check. -/
def FreshHandle (g : RowGroup) (name : Identifier) (i : Int) (h : SqliteHandle) : Prop :=
  g.FreshSlots name (.live i) h.session.state.database ∧
  ∀ saved, h.session.state.snapshot = some saved → g.FreshSlots name (.saved i) saved

/-- The copy name is fresh in every addressed file, live slot and
saved slot. Every live or saved schema family has distinct attachment
numbers, so lookup sees its entire contents. -/
def FreshSystem (g : RowGroup) (name : Identifier) (s : SqliteSystem) : Prop :=
  (∀ path db, (path, db) ∈ s.files → ⟨.file path, name⟩ ∈ g.locations → db.FreshCopyName name) ∧
    ∀ i h, (i, h) ∈ s.handles → g.FreshHandle name i h

variable {g : RowGroup} {name : Identifier}

/-- A layout for one name fixes an image when addressing it
requires that name to be fresh there. Proof sketch: each catalog
object either has no matching image or has a different folded name. -/
private theorem fixed_database (pool : List (List Value)) (img : RowImage) (db : Database)
    (names : ∀ l ∈ g.locations, l.name = name)
    (fresh : ⟨img, name⟩ ∈ g.locations → db.FreshCopyName name) :
    database (lookup (g.layout pool)) img db = db := by
  have miss (o : CatalogObject) (entry : o ∈ db.catalog) :
      lookup (g.layout pool) img o.name = none := by
    unfold lookup
    rw [List.find?_eq_none.mpr]
    · rfl
    intro x mem
    obtain ⟨l, listed, rfl⟩ := List.mem_map.mp mem
    simp [RowLocation.matchesTable, RowLocation.address, names l listed]
    intro same
    have inImage : ⟨img, name⟩ ∈ g.locations := by rw [← same, ← names l listed]; exact listed
    exact Ne.symm (fresh inImage o entry)
  unfold database
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx]
  cases hit : db.catalog[i]? with
  | none => simp
  | some obj => simp [miss obj (List.mem_of_getElem? hit)]

/-- A single-name layout on a fresh slot family fixes the entire
family. Proof sketch: each slot is accessible, so apply the database
result at each slot. -/
private theorem fixed_slots (pool : List (List Value)) (img : SchemaId → RowImage)
    (dbs : Schemas Database) (names : ∀ l ∈ g.locations, l.name = name)
    (fresh : g.FreshSlots name img dbs) :
    schemas (lookup (g.layout pool)) img dbs = dbs :=
  Schemas.mapWithId_fixed fresh.1 fun slot db found =>
    fixed_database pool _ _ names (fresh.2 slot db found)

/-- Installing a single-name layout on a fresh handle preserves it.
Proof sketch: apply the slot result to its live and saved slots. -/
private theorem fixed_handle (pool : List (List Value)) (i : Int) (h : SqliteHandle)
    (names : ∀ l ∈ g.locations, l.name = name) (fresh : g.FreshHandle name i h) :
    onHandle (lookup (g.layout pool)) i h = h := by
  unfold onHandle onConnection
  rw [fixed_slots pool _ _ names fresh.1]
  have saved : h.session.state.snapshot.map (schemas (lookup (g.layout pool)) (.saved i)) =
      h.session.state.snapshot := by
    cases hit : h.session.state.snapshot with
    | none => rfl
    | some dbs => simp [fixed_slots pool _ _ names (fresh.2 _ hit)]
  rw [saved]

/-- Every single-name layout fixes the system under the
{name}`FreshSystem` condition for that name. Proof sketch: map
the file and handle results in their original list order. -/
theorem fixed_system (pool : List (List Value)) (s : SqliteSystem)
    (names : ∀ l ∈ g.locations, l.name = name) (fresh : g.FreshSystem name s) :
    install (lookup (g.layout pool)) s = s := by
  unfold install
  congr 1
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    rintro ⟨path, db⟩ mem
    exact congrArg (Prod.mk path) (fixed_database pool _ _ names (fresh.1 path db mem))
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    rintro ⟨i, h⟩ mem
    exact congrArg (Prod.mk i) (fixed_handle pool _ _ names (fresh.2 i h mem))

end RowGroup

/-- For an idle MAIN copy, the group's locations contain the acting
MAIN and all use the target name. Proof sketch: split private and
file-backed handles, then inspect the peers added for a shared file. -/
private theorem SqliteSystem.copyLocations_main (s : SqliteSystem) (id : Int)
    (h : SqliteHandle) (name : Identifier) (idle : h.session.state.snapshot = none) :
    let locs := s.copyLocations id h .main name
    ⟨.live id .main, name⟩ ∈ locs ∧ ∀ l ∈ locs, l.name = name := by
  intro locs
  cases owner : h.file with
  | none => simp [locs, copyLocations, owner]
  | some file =>
    refine ⟨by simp [locs, copyLocations, owner, idle], ?_⟩
    intro loc mem
    simp [locs, copyLocations, owner, idle] at mem
    rcases mem with rfl | rfl | ⟨i, peer, _, hit⟩
    · rfl
    · rfl
    obtain ⟨_, rest⟩ := hit
    split at rest
    · simp at rest; rcases rest with rfl | rfl <;> rfl
    · simp at rest; subst loc; rfl

/-- Discharge the storage condition of {name}`SqliteSystem.delayCopy_layouts`
for every pool, even a non-permutation. Assume the acting handle is
idle and satisfies {name}`RowGroup.FreshHandle`, the input database is its MAIN, the position is the
original catalog length, the name differs from the reserved sequence
name, locations come from the MAIN copy and {name}`RowGroup.FreshSystem`
holds. Installation fixes the input and replaces the new rows in the
witness schema collection by the chosen rows. This equation does not
assert that malformed row stores contain the new position.
Proof sketch: use the fresh system and handle results. Commute slot
mapping with MAIN replacement, then apply the new-table calculation
using freshness in the acting MAIN. -/
theorem SqliteSystem.copy_storage {s : SqliteSystem} {id : Int} {h : SqliteHandle}
    {g : RowGroup} {name : Identifier} {input : Database} {pos : Nat}
    (shape : CatalogTable) (handle : g.FreshHandle name id h)
    (idle : h.session.state.snapshot = none)
    (main : input = h.session.state.database.main)
    (position : pos = input.catalog.length)
    (reserved : Catalog.sequenceName.folded ≠ name.folded)
    (locs : g.locations = s.copyLocations id h .main name)
    (fresh : g.FreshSystem name s) (pool : List (List Value)) :
    let f := lookup (g.layout pool)
    let db := input.createTableWithSequence name shape
    let place := fun a : RowAssignment => h.session.state.database.setMain (db.setRows pos a.witness)
    install f s = s ∧ onHandle f id h = h ∧
      schemas f (.live id) (place g.assignment) = place {g.assignment with pool} := by
  intro f db place
  obtain ⟨hit, names⟩ := s.copyLocations_main id h name idle
  rw [← locs] at hit names
  refine ⟨g.fixed_system pool s names fresh, g.fixed_handle pool id h names handle, ?_⟩
  have absent : input.FreshCopyName name := by
    rw [main]
    exact handle.1.2 .main _ (Schemas.get_main _) hit
  have fixed := g.fixed_slots pool _ _ names handle.1
  unfold schemas at fixed
  unfold schemas place f db
  rw [Schemas.mapWithId_setMain, fixed, position]
  exact congrArg h.session.state.database.setMain (LayoutAssignment.database_copy
    input name shape absent reserved _ _ _ _ (g.copy_lookup pool name _ names hit))

variable {s : SqliteSystem} {id : Int} {h : SqliteHandle} {p : PreparedSql}
    {profile : Profile} {clock : Option Clock} {index : Nat} {params : List Value}
    {answer : SystemExecution} {g : RowGroup}
    {target : Connection} {pos : Nat} {name : Identifier} {shape : CatalogTable}
    {flex : List Bool} {q : Resolved.Query} {subs : List Resolved.Query}
    {value : Int} {frame : Database}

/-- For every successful delayed MAIN copy with an idle handle, local
checks, no private edit or unique keys, and known focus, scan and clock,
assume a fresh table name distinct from the sequence name, appended at
the end of the catalog. Require {name}`RowGroup.FreshSystem` and
{name}`RowGroup.FreshHandle` for the execution handle. Ordinary published
attempts then cover exactly the installed pool permutations or begin
with a coverage gap. No claim follows for failed premises.
Proof sketch: recover the copy locations, apply {name}`SqliteSystem.copy_storage`
for each pool and use {name}`SqliteSystem.delayCopy_layouts`. -/
theorem SqliteSystem.delayCopy_fresh
    (hit : s.delayCopy id h p profile clock index params = some (answer, g))
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (localOnly : (p.livePlan h).checkAll = false)
    (main : (p.livePlan h).slot = .main) (edit : (p.livePlan h).privateEdit = none)
    (idle : h.session.state.snapshot = none) (snap : target.state.snapshot = none)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok frame)
    (free : (target.state.database.createTableWithSequence name shape).keys pos ⟨shape, []⟩ = [])
    (input : target.state.database = h.session.state.database.main)
    (position : pos = target.state.database.catalog.length)
    (reserved : Catalog.sequenceName.folded ≠ name.folded)
    (fresh : g.FreshSystem name s) (handle : g.FreshHandle name id h) :
    ∃ attempts, (p.livePlan h).attempts h.session profile clock index params = .ok attempts ∧
      ((∀ out, out ∈ attempts.map (Except.map (s.publishCopy id h p)) ↔
        ∃ pool, pool.Perm g.assignment.pool ∧
          Except.ok ⟨answer.output, install (lookup (g.layout pool)) answer.next⟩ = out) ∨
       ∃ rest, attempts = .error unmodeledHere :: rest) := by
  obtain ⟨_, locs, _⟩ := delayCopy_attempts hit stmt localOnly focus time scan free
  rw [main] at locs
  exact delayCopy_layouts hit stmt localOnly main edit idle snap focus time scan free
    (Schemas.replace_main _) (fun pool _ => copy_storage shape handle idle input position
      reserved locs fresh pool)

end Belay.Sqlite.Model
