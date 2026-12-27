module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import Belay.Sqlite.Model.Catalog
import Belay.Sqlite.Model.Values
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowLayout
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! The layout product stays reconstructible when a continuation checks
every retained permutation witness against its own successor. -/

namespace Belay.Sqlite.Model

namespace LayoutAssignment

/-- Pair a physical address with the rows expected before replacement. -/
private def prior (x : LayoutChange) := (x.location.address, x.before)

/-- For every list of valid components, any realized patch has the
same multiset of addresses and prior rows as a successful sample. If a
component is invalid, the sample fails or the patch is outside the product,
there is no claim. Proof sketch: induct over the components. A permutation
changes only the new rows. For finite alternatives use the permutation
condition in {name}`SqliteComponent.Valid`, then append the suffix. -/
private theorem prior_perm {cs : List SqliteComponent} {a b : LayoutAssignment}
    (valid : ∀ c ∈ cs, c.Valid) (real : Realizes cs a) (chosen : sample cs = some b) :
    (a.map prior).Perm (b.map prior) := by
  induction cs generalizing a b with
  | nil =>
    cases chosen
    change a = [] at real
    simp [real]
  | cons c cs ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := real
    simp only [sample] at chosen
    cases head : c.sample <;> rw [head] at chosen
    · contradiction
    cases tail : sample cs <;> rw [tail] at chosen
    · contradiction
    cases chosen
    rw [List.map_append, List.map_append]
    refine List.Perm.append ?_ (ih (fun d m => valid d (List.mem_cons_of_mem _ m)) hy tail)
    have hc := valid c List.mem_cons_self
    cases c with
    | permutation g =>
      obtain ⟨pool, _, rfl⟩ := hx
      cases head
      simp [RowGroup.layout, prior, Function.comp_def]
    | alternatives choices =>
      cases choices with
      | nil => contradiction
      | cons first rest =>
        cases head
        rcases List.mem_cons.mp hx with rfl | m
        · exact List.Perm.refl _
        · exact hc.2.2 x m

/-- In any system, locations with a common physical address read the
same rows, including a shared failure. Proof sketch: equal folded names
agree under {name}`Catalog.findTable_sameName`. -/
private theorem read_address {a b : RowLocation} (same : a.address = b.address) (s : SqliteSystem) :
    a.read s = b.read s := by
  obtain ⟨i, left⟩ := a
  obtain ⟨j, right⟩ := b
  simp only [RowLocation.address, Prod.mk.injEq] at same
  obtain ⟨rfl, names⟩ := same
  have eq : left.sameName right = true := by simp [Identifier.sameName_eq, names]
  simp only [RowLocation.read, Catalog.findTable_sameName _ left right eq]

/-- For every component list, witness system and patch, if
{name}`WellFormed` holds on that system and {name}`Realizes` admits the
patch, then {name}`rebuild` returns some system. This includes the empty
product. Invalid candidates and patches outside the product impose no
condition. The conclusion concerns reconstruction alone.

Proof sketch: every admitted patch has a permutation of the sample's
address and prior row pairs. Distinct addresses and every successful
lookup therefore transfer from the sample, including when names
use different capitalizations. -/
theorem rebuild_exists {cs : List SqliteComponent} {s : SqliteSystem} {a : LayoutAssignment}
    (wf : WellFormed cs s) (real : Realizes cs a) : ∃ t, rebuild a s = some t := by
  obtain ⟨valid, b, chosen, unique, rows⟩ := wf
  have perm := prior_perm valid real chosen
  have nd : (a.map (·.location.address)).Nodup := by
    have same := perm.map Prod.fst
    simp only [List.map_map, Function.comp_def, prior] at same
    exact same.nodup_iff.mpr unique
  have ok : a.all (fun x => x.location.read s == some x.before) := by
    apply List.all_eq_true.mpr
    intro x member
    have hit := perm.mem_iff.mp (List.mem_map_of_mem member)
    obtain ⟨y, mem, same⟩ := List.mem_map.mp hit
    obtain ⟨loc, before⟩ := Prod.mk.inj same
    rw [← read_address loc, (rows y mem).1, before]
    simp
  simp only [rebuild, nd, ok, and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

end LayoutAssignment
namespace RowImage

/-- Look up a database in a committed file, a live schema or a saved
snapshot. A missing file, handle, snapshot or schema gives no image. -/
private def imageAt (s : SqliteSystem) : RowImage → Option Database
  | .file path => s.committed path
  | .live id slot => do (← s.handles.lookup id).session.state.database.get slot
  | .saved id slot => do (← (← s.handles.lookup id).session.state.snapshot).get slot

/-- Putting a new first binding and removing all older copies returns
the new value at that key and preserves first lookup at every other key. -/
private theorem update_lookup {A B : Type} [BEq A] [LawfulBEq A] [DecidableEq A]
    (xs : List (A × B)) (id i : A) (b : B) :
    ((id, b) :: xs.filter (·.1 != id)).lookup i = if i = id then some b else xs.lookup i := by
  by_cases same : i = id
  · simp [same, List.lookup]
  simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr same, same, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨j, a⟩ := pair
    by_cases key : j = id
    · subst j; simp [List.lookup, beq_eq_false_iff_ne.mpr same, ih]
    · simp [key, List.lookup, ih]

/-- If a new handle preserves all live and saved lookups of the first
handle at its ID, installing it preserves each image lookup in the system. -/
private theorem put_image {s : SqliteSystem} {id : Int} {h k : SqliteHandle}
    (found : s.handles.lookup id = some h)
    (live : ∀ i, k.session.state.database.get i = h.session.state.database.get i)
    (saved : ∀ i, (k.session.state.snapshot.bind (·.get i)) =
      (h.session.state.snapshot.bind (·.get i))) (img : RowImage) :
    imageAt (s.putHandle id k) img = imageAt s img := by
  cases img with
  | file => rfl
  | live who slot | saved who slot =>
    by_cases same : who = id
    · subst who
      simp only [imageAt, SqliteSystem.putHandle, update_lookup, ↓reduceIte, found, Option.bind_eq_bind,
        Option.bind_some, live, saved]
    · simp [imageAt, SqliteSystem.putHandle, update_lookup, same]

/-- Replacing a present slot with its own value preserves every lookup
in the resulting family whenever replacement succeeds. -/
private theorem replace_same {s v : Schemas Database} {slot : SchemaId} {db : Database}
    (old : s.get slot = some db) (new : s.replace slot db = some v) (i : SchemaId) :
    v.get i = s.get i := by
  rw [Schemas.get_replace new]
  split
  · subst i; exact old.symm
  · rfl

/-- For every image and change that returns its input whenever it
succeeds, successful {name}`RowImage.modify` implies an original database
exists, the change succeeds on it, and every image lookup stays equal.
It imposes no condition after failure. Proof sketch: use the first binding
law for files and handles. For live and saved schemas, replacing the
selected value preserves lookups even when the handle moves to the front. -/
private theorem modify_same {image : RowImage} {s t : SqliteSystem} {f : Database → Option Database}
    (unchanged : ∀ a b, f a = some b → b = a)
    (ok : image.modify s f = some t) :
    ∃ db, imageAt s image = some db ∧ f db = some db ∧ ∀ i, imageAt t i = imageAt s i := by
  cases image with
  | file path =>
    simp [modify, Option.bind_eq_some_iff] at ok
    obtain ⟨db, found, new, built, rfl⟩ := ok
    have eq := unchanged db new built
    subst new
    refine ⟨db, found, built, ?_⟩
    intro i
    cases i with
    | live | saved => rfl
    | file name =>
      simp only [imageAt, SqliteSystem.store, SqliteSystem.committed, update_lookup]
      split
      · subst name; exact found.symm
      · rfl
  | live who slot =>
    simp [modify, Option.bind_eq_some_iff] at ok
    obtain ⟨h, found, images, ⟨db, get, new, built, replaced⟩, rfl⟩ := ok
    have eq := unchanged db new built
    subst new
    refine ⟨db, by simp [imageAt, found, get], built, ?_⟩
    exact put_image found (replace_same get replaced) (fun _ => rfl)
  | saved who slot =>
    simp [modify, Option.bind_eq_some_iff] at ok
    obtain ⟨h, found, snap, before, images, ⟨db, get, new, built, replaced⟩, rfl⟩ := ok
    have eq := unchanged db new built
    subst new
    refine ⟨db, by simp [imageAt, found, before, get], built, ?_⟩
    refine put_image found ?_ ?_
    · intro i; rfl
    intro i
    rw [before]
    exact replace_same get replaced i

/-- Setting a list position to its current value preserves the list,
including positions outside the list where the fallback is ignored. -/
private theorem set_current {A : Type} (xs : List A) (i : Nat) (fallback : A) :
    xs.set i (xs.getD i fallback) = xs := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i
    · rfl
    · exact congrArg (List.cons x) (ih _)

/-- The single-table check in {name}`RowAssignment.replaceWitness`
when the old and new assignments coincide. -/
private abbrev checkTable (old : List Row) (loc : RowLocation) (db : Database) : Option Database := do
  let (position, _) ← db.catalog.findTable loc.name
  let table ← db.table position
  guard (table.rows == old)
  return db.setRows position old

/-- Any successful self-replacement returns the unchanged database and
the original named table reads back the expected rows. -/
private theorem checked {old : List Row} {loc : RowLocation} {db result : Database}
    (ok : checkTable old loc db = some result) :
    result = db ∧ (do
      let (position, _) ← db.catalog.findTable loc.name
      return (← db.table position).rows) = some old := by
  simp [checkTable, Option.bind_eq_some_iff, guard] at ok
  obtain ⟨pos, ⟨_, found⟩, table, lookup, rfl, rfl⟩ := ok
  constructor
  · rw [Database.table_eq] at lookup
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lookup
    simp only [Database.setRows_eq, set_current]
  · simp [found, lookup]

/-- Every {name}`RowLocation.read` first finds the image and then
looks up the table and returns its rows, propagating missing results. -/
private theorem read_at (loc : RowLocation) (s : SqliteSystem) :
    loc.read s = (do
      let db ← imageAt s loc.image
      let (pos, _) ← db.catalog.findTable loc.name
      return (← db.table pos).rows) := by
  obtain ⟨image, name⟩ := loc
  cases image <;> simp [RowLocation.read, imageAt, Option.bind_assoc]

/-- For every row assignment, list of locations and system, suppose
{name}`RowAssignment.replaceWitness` succeeds using that assignment on
both sides. Each listed location already reads its {name}`RowAssignment.witness`
in the original system. Failure and empty lists impose no requirements.
The resulting system can have a different file or handle order.

Proof sketch: induct over the checked locations. The head operation
verifies the table and leaves each image lookup unchanged. Transfer the
tail lookups back to the original system using that equality. -/
theorem replaceWitness_reads {a : RowAssignment} {locations : List RowLocation} {s : SqliteSystem}
    (ok : (a.replaceWitness a locations s).isSome) :
    ∀ loc ∈ locations, loc.read s = some a.witness := by
  induction locations generalizing s with
  | nil => simp
  | cons loc rest ih =>
    change ((loc :: rest).foldlM
      (fun sys (item : RowLocation) => item.image.modify sys (checkTable a.witness item)) s).isSome at ok
    rw [List.foldlM_cons] at ok
    cases step : loc.image.modify s (checkTable a.witness loc) <;> rw [step] at ok
    · contradiction
    obtain ⟨db, found, hit, reads⟩ := modify_same (fun _ _ h => (checked h).1) step
    intro item member
    rcases List.mem_cons.mp member with rfl | m
    · rw [read_at, found]
      exact (checked hit).2
    · have good := ih ok item m
      rw [read_at, reads] at good
      rwa [read_at]

end RowImage
namespace LayoutAssignment

/-- For every successful sample of a list that maps entirely to
permutation groups, each sampled change belongs to a listed group and
expects its witness. Empty samples impose no condition.
Proof sketch: split membership between the first layout and the tail,
then recover the original location from the group layout. -/
private theorem sampled_group {cs : List SqliteComponent} {a : LayoutAssignment}
    (picked : sample cs = some a) {x : LayoutChange} (member : x ∈ a)
    {groups : List RowGroup}
    (mapped : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups) :
    ∃ g ∈ groups, x.location ∈ g.locations ∧ x.before = g.assignment.witness := by
  induction cs generalizing groups a with
  | nil => cases picked; contradiction
  | cons c cs ih =>
    rw [List.mapM_cons] at mapped
    cases c with
    | alternatives => contradiction
    | permutation g =>
      generalize eq : (cs.mapM _ : Option (List RowGroup)) = rest at mapped
      cases rest with
      | none => contradiction
      | some gs =>
        cases mapped
        simp only [sample, SqliteComponent.sample] at picked
        cases tail : sample cs <;> rw [tail] at picked
        · contradiction
        cases picked
        rcases List.mem_append.mp member with first | last
        · obtain ⟨loc, hit, rfl⟩ := List.mem_map.mp first
          exact ⟨g, List.mem_cons_self, hit, rfl⟩
        · obtain ⟨other, hit, props⟩ := ih tail last eq
          exact ⟨other, List.mem_cons_of_mem _ hit, props⟩

/-- For every component list and two systems, suppose the components
are {name}`WellFormed` on the first system. Assume that extracting every
permutation group succeeds and that each group passes its own
{name}`RowAssignment.replaceWitness` check on the second system. Then
the same components are {name}`WellFormed` on the second system. An empty
list needs no checks. A failed extraction, failed check or invalid
initial candidate gives no conclusion.

Proof sketch: reuse the sample, distinct addresses and unchanged rows
from the first system. Each sample entry belongs to a checked group.
Apply {name}`RowImage.replaceWitness_reads` to recover the prior rows
on the second system. -/
theorem WellFormed.continue_groups {cs : List SqliteComponent} {s t : SqliteSystem}
    {groups : List RowGroup} (wf : WellFormed cs s)
    (mapped : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (guarded : groups.all (fun g =>
      (g.assignment.replaceWitness g.assignment g.locations t).isSome)) :
    WellFormed cs t := by
  obtain ⟨valid, a, sample, unique, rows⟩ := wf
  refine ⟨valid, a, sample, unique, ?_⟩
  intro x member
  obtain ⟨g, hit, loc, prior⟩ := sampled_group sample member mapped
  rw [prior]
  exact ⟨RowImage.replaceWitness_reads (List.all_eq_true.mp guarded g hit) _ loc,
    prior.symm.trans (rows x member).2⟩

end LayoutAssignment
end Belay.Sqlite.Model
