module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
public import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Unique storage addresses let reconstruction skip writes to identical rows. -/

namespace Belay.Sqlite.Model

/-- Look up a database in any system by physical image. This lets
the uniqueness condition cover committed files and both current and
saved schemas. Return none for an absent image. -/
def RowImage.stored (i : RowImage) (s : SqliteSystem) : Option Database :=
  match i with
  | .file path => s.committed path
  | .live id slot => do (← s.handles.lookup id).session.state.database.get slot
  | .saved id slot => do (← (← s.handles.lookup id).session.state.snapshot).get slot

/-- A system has stable storage when file paths and handle IDs
are each unique, every live and every present saved schema family
satisfies {name}`Schemas.ValidSlots`, and every database returned by
{name}`RowImage.stored` has distinct folded catalog names. Missing images
impose no condition. The installer addresses rows by folded name alone. -/
structure SqliteSystem.StableStorage (s : SqliteSystem) : Prop where
  /-- Unique committed file paths. -/
  files : (s.files.map Prod.fst).Nodup
  /-- Unique open connection IDs. -/
  handles : (s.handles.map Prod.fst).Nodup
  /-- For every listed handle its live family satisfies {name}`Schemas.ValidSlots`. -/
  live : ∀ id h, (id,h) ∈ s.handles → h.session.state.database.ValidSlots
  /-- For every listed handle each present snapshot satisfies {name}`Schemas.ValidSlots`. -/
  saved : ∀ id h, (id,h) ∈ s.handles → ∀ schemas,
    h.session.state.snapshot = some schemas → schemas.ValidSlots
  /-- For every image and database returned by {name}`RowImage.stored`, folded names are unique. -/
  names : ∀ i db, RowImage.stored i s = some db →
    (db.catalog.map (·.name.folded)).Nodup

namespace LayoutAssignment

/-- In a list with distinct keys, each pair is reached by its lookup.
Proof sketch: discard the preceding entries by distinctness. -/
private theorem ownKey {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {k : α} {v : β} (keys : (xs.map Prod.fst).Nodup) (member : (k,v) ∈ xs) :
    xs.lookup k = some v := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    simp only [List.map_cons, List.nodup_cons] at keys
    rcases List.mem_cons.mp member with rfl | rest
    · simp
    · have diff : p.1 ≠ k := fun eq => keys.1 (List.mem_map.mpr ⟨(k,v), rest, eq.symm⟩)
      have unequal : (k == p.1) = false := by simp [Ne.symm diff]
      simp [List.lookup, unequal, ih keys.2 rest]

/-- Every selected change is for this exact image and folded name.
Proof sketch: use the predicate and membership of the first match. -/
private theorem lookup_hit {a : LayoutAssignment} {i : RowImage} {name : Identifier}
    {rows : List Row} (found : lookup a i name = some rows) :
    ∃ x ∈ a, x.location.image = i ∧ x.location.name.folded = name.folded ∧ x.after = rows := by
  unfold lookup at found
  obtain ⟨x, hit, eq⟩ := Option.map_eq_some_iff.mp found
  have matched := List.find?_some hit
  simp only [RowLocation.matchesTable, RowLocation.address, decide_eq_true_eq, Prod.mk.injEq] at matched
  exact ⟨x, List.mem_of_find?_eq_some hit, matched.1, matched.2, eq⟩

/-- Matching by folded name identifies the actual position read, even if
the caller used another spelling. Proof sketch: identify the position
returned by findTable via the distinct folded names. -/
private theorem ownRows {s : SqliteSystem} {loc : RowLocation} {db : Database}
    {j : Nat} {obj : CatalogObject} {before rows : List Row}
    (names : (db.catalog.map (·.name.folded)).Nodup)
    (stored : loc.image.stored s = some db) (read : loc.read s = some before)
    (entry : db.catalog[j]? = some obj) (same : loc.name.folded = obj.name.folded)
    (values : db.rows[j]? = some rows) : before = rows := by
  unfold RowLocation.read at read
  have reduced : (do
      let d ← loc.image.stored s
      let (pos, _) ← d.catalog.findTable loc.name
      return (← d.table pos).rows : Option (List Row)) = some before := by
    cases eq : loc.image <;> simp only [eq, RowImage.stored, bind_assoc] at read ⊢ <;> exact read
  clear read
  rw [stored] at reduced
  simp only [bind, Option.bind] at reduced
  cases found : db.catalog.findTable loc.name with
  | none => simp [found] at reduced
  | some result =>
    obtain ⟨k, shape⟩ := result
    obtain ⟨actual, index, _, folded⟩ := Catalog.findTable_some _ _ _ _ found
    have bound : j < (db.catalog.map (·.name.folded)).length := by
      simpa using (List.getElem?_eq_some_iff.mp entry).choose
    have eq : j = k := names.eq_of_getElem?_eq bound (by
      simp only [List.getElem?_map, entry, index, Option.map_some, folded, same])
    subst k
    simpa [found, db.table_of_findTable _ _ _ found, List.getD_eq_getElem?_getD, values] using reduced.symm

/-- Each row list is unchanged when all replacements agree with their reads.
Proof sketch: resolve the selected assignment at each visited position. -/
private theorem fixedDatabase {s : SqliteSystem} {a : LayoutAssignment}
    (regular : s.StableStorage) (read : ∀ x ∈ a, x.location.read s = some x.before)
    (same : ∀ x ∈ a, x.before = x.after) {i : RowImage} {db : Database}
    (stored : i.stored s = some db) : database (lookup a) i db = db := by
  unfold database
  suffices (db.rows.mapIdx fun j rows => match db.catalog[j]? with
    | none => rows
    | some obj => (lookup a i obj.name).getD rows) = db.rows by exact congrArg (fun rs => { db with rows := rs }) this
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_mapIdx]
  cases values : db.rows[j]? with
  | none => rfl
  | some rows =>
    cases entry : db.catalog[j]? with
    | none => simp
    | some obj =>
      cases hit : lookup a i obj.name with
      | none => simp [hit]
      | some changed =>
        obtain ⟨x, member, image, folded, after⟩ := lookup_hit hit
        have eq := ownRows (regular.names i db stored) (image ▸ stored : x.location.image.stored s = some db)
          (read x member) entry folded values
        have fixed : changed = rows := after.symm.trans ((same x member).symm.trans eq)
        simp [hit, fixed]

/-- For any system satisfying {name}`SqliteSystem.StableStorage` and
any patch, suppose every entry reads its before rows and writes those
same rows. Then {name}`install` with {name}`lookup` of that patch preserves
the system. Empty patches qualify vacuously. Failed premises give no
guarantee. Proof sketch: each visited file, handle and schema slot can
be read by its key, so every row list stays unchanged. -/
theorem install_unchanged {s : SqliteSystem} {a : LayoutAssignment}
    (regular : s.StableStorage) (read : ∀ x ∈ a, x.location.read s = some x.before)
    (same : ∀ x ∈ a, x.before = x.after) : install (lookup a) s = s := by
  unfold install
  conv => rhs; change SqliteSystem.mk s.files s.handles
  congr 1
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    rintro ⟨path, db⟩ member
    have stored : (RowImage.file path).stored s = some db := ownKey regular.files member
    exact congrArg (Prod.mk path) (fixedDatabase regular read same stored)
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    rintro ⟨key, h⟩ member
    have found := ownKey regular.handles member
    let state := h.session.state
    have live : schemas (lookup a) (.live key) state.database = state.database := by
      apply Schemas.mapWithId_fixed (regular.live key h member)
      intro i db current
      apply fixedDatabase regular read same
      simpa [RowImage.stored, found, state] using current
    have saved : state.snapshot.map (schemas (lookup a) (.saved key)) = state.snapshot := by
      cases snapshot : state.snapshot with
      | none => rfl
      | some family =>
        apply congrArg some
        apply Schemas.mapWithId_fixed (regular.saved key h member family snapshot)
        intro i db current
        apply fixedDatabase regular read same
        change h.session.state.snapshot = some family at snapshot
        simpa [RowImage.stored, found, snapshot] using current
    dsimp only [state] at live saved
    simp only [live, saved]
    rfl

/-- For all input and output systems and patches, if the input
satisfies {name}`SqliteSystem.StableStorage` and {name}`rebuild` returns
that output, {name}`install` with the patch {name}`lookup` gives the same
output. Unstable storage or a failed reconstruction gives no guarantee.
Proof sketch: recover the read test and apply the identity law if needed. -/
theorem install_of_rebuild {s t : SqliteSystem} {a : LayoutAssignment}
    (regular : s.StableStorage) (ok : rebuild a s = some t) : install (lookup a) s = t := by
  unfold rebuild at ok
  split at ok
  · rename_i valid
    split at ok
    · rename_i fixed
      cases ok
      exact install_unchanged regular
        (fun x mem => eq_of_beq (List.all_eq_true.mp valid.2 x mem))
        (fun x mem => eq_of_beq (List.all_eq_true.mp fixed x mem))
    · exact Option.some.inj ok
  · contradiction

end LayoutAssignment
end Belay.Sqlite.Model
