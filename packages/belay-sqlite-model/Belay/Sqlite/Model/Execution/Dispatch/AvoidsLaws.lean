module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.WriteFootprint
public import Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import Belay.Sqlite.Model.Execution.Dispatch.FootprintLaws
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Disjoint physical reads agree for every combination of permutation layouts. -/

namespace Belay.Sqlite.Model
open LayoutAssignment


/-- File installation retains file order, so the first matching path
keeps its database with just the specified rows installed. -/
private theorem committed_install (f : Lookup) (s : SqliteSystem) (file : String) :
    (install f s).committed file = (s.committed file).map (database f (.file file)) := by
  unfold SqliteSystem.committed
  change (s.files.map (fun p => (p.1, database f (.file p.1) p.2))).lookup file = _
  induction s.files with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨key, db⟩
    by_cases e : file = key
    · simp [List.lookup, e]
    · simp [List.lookup, beq_eq_false_iff_ne.mpr e, ih]

/-- Access the database containing a row location before looking up its table. -/
private def RowImage.fetch (image : RowImage) (s : SqliteSystem) : Option Database :=
  match image with
  | .file path => s.committed path
  | .live id slot => do (← s.handles.lookup id).session.state.database.get slot
  | .saved id slot => do (← (← s.handles.lookup id).session.state.snapshot).get slot

/-- Installation transforms the selected database and preserves absence.
Proof sketch: separate files, live databases and transaction snapshots. -/
private theorem RowImage.fetch_install (image : RowImage) (f : Lookup) (s : SqliteSystem) :
    image.fetch (install f s) = (image.fetch s).map (database f image) := by
  cases image with
  | file path => exact committed_install f s path
  | live id slot =>
    cases get : s.handles.lookup id <;>
      simp [fetch, lookup_install, get, onHandle, onConnection]
  | saved id slot =>
    cases get : s.handles.lookup id with
    | none => simp [fetch, lookup_install, get]
    | some h =>
      cases snap : h.session.state.snapshot <;>
        simp [fetch, lookup_install, get, snap, onHandle, onConnection]

/-- For every system, location and assignment whose physical addresses
all differ from the location, {Lean.Doc.name}`RowLocation.read` returns the same
result after {Lean.Doc.name}`install`, including a missing database or table.
For example, TEMP can change while MAIN stays fixed. A change at the
same folded name in the same image falls outside the claim.
Proof sketch: use the first matching catalog entry to recover its folded
name. Disjointness leaves that row list unchanged, even if absent. -/
theorem RowLocation.read_install_of_disjoint (s : SqliteSystem) (loc : RowLocation)
    (xs : LayoutAssignment) (away : ∀ x ∈ xs, loc.address ≠ x.location.address) :
    loc.read s = loc.read (install (lookup xs) s) := by
  let readTable := fun db : Database => do
    let (pos, _) ← db.catalog.findTable loc.name
    return (← db.table pos).rows
  have read_eq (t : SqliteSystem) : loc.read t = (loc.image.fetch t).bind readTable := by
    unfold RowLocation.read RowImage.fetch
    cases loc.image <;> simp [readTable, Option.bind_assoc]
  rw [read_eq, read_eq]
  rw [RowImage.fetch_install]
  cases loc.image.fetch s with
  | none => rfl
  | some db =>
    cases found : db.catalog.findTable loc.name with
    | none => simp [readTable, database, found]
    | some hit =>
      rcases hit with ⟨pos, shape⟩
      obtain ⟨obj, atPos, _, name⟩ := Catalog.findTable_some _ _ _ _ found
      have untouched : lookup xs loc.image obj.name = none := by
        have miss : xs.find? (fun x => x.location.matchesTable loc.image obj.name) = none := by
          apply List.find?_eq_none.mpr
          intro x hx matchName
          apply away x hx
          simp [RowLocation.matchesTable, name] at matchName
          exact matchName.symm
        simp [lookup, miss]
      simp [readTable, database, found, Database.table_eq, List.getD_eq_getElem?_getD,
        List.getElem?_mapIdx, atPos, untouched]

/-- Each change in a realized layout of permutation components comes
from a location of one of the returned groups. A failed traversal or
an unrealized assignment gives no conclusion. Proof sketch: split each
component from the remaining product, then invert the location map. -/
private theorem realized_location {cs : List SqliteComponent} {groups : List RowGroup}
    {xs : LayoutAssignment} (only : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (real : Realizes cs xs) (x : LayoutChange) (mem : x ∈ xs) :
    ∃ g ∈ groups, x.location ∈ g.locations := by
  induction cs generalizing groups xs with
  | nil =>
    simp [Realizes] at real
    simp [real] at mem
  | cons c cs ih =>
    rw [List.mapM_cons] at only
    cases c with
    | alternatives => contradiction
    | permutation g =>
      cases rest : cs.mapM (fun
          | .permutation g => some g
          | .alternatives _ => none) with
      | none => simp [rest] at only
      | some gs =>
        simp [rest] at only
        subst groups
        obtain ⟨a, b, permit, tail, rfl⟩ := real
        rcases List.mem_append.mp mem with left | right
        · obtain ⟨values, _, rfl⟩ := permit
          refine ⟨g, List.mem_cons_self, ?_⟩
          unfold RowGroup.layout at left
          obtain ⟨loc, found, rfl⟩ := List.mem_map.mp left
          exact found
        · obtain ⟨other, found, child⟩ := ih rest tail right
          exact ⟨other, List.mem_cons_of_mem _ found, child⟩

/-- For every system, footprint and component list, suppose projecting
the permutation groups succeeds and {name}`Footprint.avoids` accepts
them. Every assignment satisfying {name}`Realizes` then preserves
{name}`Footprint.Agrees` between the system and its installation.
For example, the result covers every order of an unread table. The
test rejects whole-system footprints and writes. A failed projection
or test gives no claim.
Proof sketch: every location in the assignment comes from a group.
Disjointness preserves that read's full layout, which suffices for
all four kinds of read requirement. -/
theorem Footprint.agrees_install_of_avoids (fp : Footprint) (s : SqliteSystem)
    {cs : List SqliteComponent} {groups : List RowGroup} {xs : LayoutAssignment}
    (only : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (away : fp.avoids groups = true) (real : Realizes cs xs) :
    fp.Agrees s (install (lookup xs) s) := by
  cases fp with
  | wholeSystem => contradiction
  | known reads writes =>
    simp only [avoids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at away
    intro r mem
    apply r.layout_implies
    apply RowLocation.read_install_of_disjoint
    intro x hit
    obtain ⟨g, found, loc⟩ := realized_location only real x hit
    exact away.2 r mem g found x.location loc

/-- For every candidate whose permutation groups are extracted and
accepted by {name}`Footprint.avoids`, the witness and every system
in {name}`RowCandidate.representation` agree on the footprint.
An empty read list imposes no conditions. Rejected tests and systems
outside the representation give no guarantee.
Proof sketch: recover a realized assignment from the product. A
successful rebuild either keeps the witness or installs exactly
that assignment. -/
theorem Footprint.agrees_candidate_of_avoids (fp : Footprint) (c : RowCandidate)
    {groups : List RowGroup} {t : SqliteSystem}
    (only : c.components.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (away : fp.avoids groups = true) (rep : RowCandidate.representation.γ c t) :
    fp.Agrees c.system t := by
  simp only [RowCandidate.representation, RowCandidate.choices, List.nil_append] at rep
  obtain ⟨xs, ⟨a, real, rfl⟩, rebuilt⟩ := rep
  unfold rebuild at rebuilt
  split at rebuilt
  · split at rebuilt
    · cases rebuilt
      exact fp.refl c.system
    · cases rebuilt
      exact fp.agrees_install_of_avoids c.system only away real
  · contradiction

/-- For every system and every assignment realized by components that
project to the given groups, if {name}`Footprint.clears` accepts the reads
and writes then installation preserves all reads and the assignment has
no replacement at any written location. Empty lists impose no requirements.
No claim follows if component projection or clearance fails.

Proof sketch: apply read disjointness to the combined list. Every actual
change belongs to one of the groups checked against each write. -/
theorem Footprint.agrees_install_of_clears (s : SqliteSystem)
    {cs : List SqliteComponent} {groups : List RowGroup} {xs : LayoutAssignment}
    {reads : List ReadRequirement} {writes : List RowLocation}
    (only : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (away : (Footprint.known reads writes).clears groups = true) (real : Realizes cs xs) :
    (Footprint.known reads writes).Agrees s (install (lookup xs) s) ∧
      ∀ loc ∈ writes, lookup xs loc.image loc.name = none := by
  let all := Footprint.known (reads ++ writes.map ReadRequirement.layout) []
  have clear : all.avoids groups = true := away
  constructor
  · intro r hr
    exact all.agrees_install_of_avoids s only clear real r (List.mem_append_left _ hr)
  intro loc hit
  have miss : xs.find? (fun x => x.location.matchesTable loc.image loc.name) = none := by
    apply List.find?_eq_none.mpr
    intro x hx eq
    obtain ⟨g, found, member⟩ := realized_location only real x hx
    simp only [all, avoids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at clear
    apply clear.2 (.layout loc) (by simp [hit]) g found _ member
    simp [RowLocation.matchesTable] at eq
    exact eq.symm
  simp [lookup, miss]

end Belay.Sqlite.Model
