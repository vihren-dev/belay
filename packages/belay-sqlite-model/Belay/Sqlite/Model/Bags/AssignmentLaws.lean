module

public import Belay.Core.Symbolic
public import Belay.Sqlite.Model.Bags.Assignment

public section

set_option doc.verso true

/-! Interpret a group as all pairings of its remaining slots and row
occurrences, ignoring the order in which the pairs are listed. -/

namespace Belay.Sqlite.Model.Bags.Assignment

variable {α : Type} {s : Assignment α} {entries : List (Nat × α)}

/-- The number of free {name}`slots` equals the size of the {name}`pool`.
The keys of the {name}`pins` followed by all free slots have no duplicates. -/
def Valid (s : Assignment α) : Prop :=
  s.slots.length = s.pool.length ∧ (s.pins.map Prod.fst ++ s.slots).Nodup

/-- There is a list of remaining pairs such that the entries permute
the {name}`pins` followed by those pairs. Their first components permute
the free {name}`slots` and their second components permute the {name}`pool`. -/
def Realizes (s : Assignment α) (entries : List (Nat × α)) : Prop :=
  ∃ rest, entries.Perm (s.pins ++ rest) ∧
    (rest.map Prod.fst).Perm s.slots ∧ (rest.map Prod.snd).Perm s.pool

/-- Interpret an assignment as a set of concrete tables. -/
def representation : Core.Representation (Assignment α) (List (Nat × α)) :=
  ⟨Realizes⟩

/-- For every starting slot and list of rows, {name}`fresh` produces
a {name}`Valid` assignment. Proof sketch: they form an increasing range. -/
theorem valid_fresh (k : Nat) (xs : List α) : (fresh k xs).Valid := by
  simp [Valid, fresh, List.nodup_range']

/-- For every {name}`Valid` assignment, {name}`Realizes` holds for its
{name}`Assignment.sample`. Proof sketch: equal
lengths make both zip projections exact. -/
theorem Valid.sample (h : s.Valid) : s.Realizes s.sample := by
  refine ⟨_, .refl _, ?_, ?_⟩
  · rw [List.map_fst_zip (Nat.le_of_eq h.1)]
  · rw [List.map_snd_zip (Nat.le_of_eq h.1.symm)]

/-- Whenever {name}`Realizes` holds, the number of entries equals the
number of {name}`pins` plus the number of free {name}`slots`. Proof sketch: count the pairs
using the permutation of residual slots. -/
theorem Realizes.size (h : s.Realizes entries) :
    entries.length = s.pins.length + s.slots.length := by
  obtain ⟨rest, he, hk, _⟩ := h
  rw [he.length_eq, List.length_append, ← hk.length_eq, List.length_map]

/-- Reorder a matching into slot order. Proof sketch: extract the
pair at the first key and recurse on all other pairs. -/
private theorem reorder {keys : List Nat} (h : (entries.map Prod.fst).Perm keys) :
    ∃ ys, ys.Perm (entries.map Prod.snd) ∧ entries.Perm (keys.zip ys) := by
  induction keys generalizing entries with
  | nil =>
    have e : entries = [] := List.map_eq_nil_iff.mp h.eq_nil
    subst entries
    exact ⟨[], .refl _, .refl _⟩
  | cons k ks ih =>
    obtain ⟨⟨j, a⟩, mem, eq⟩ := List.mem_map.mp (h.mem_iff.mpr (.head _))
    change j = k at eq
    subst j
    obtain ⟨xs, zs, rfl⟩ := List.append_of_mem mem
    have move : (xs ++ (k, a) :: zs).Perm ((k, a) :: (xs ++ zs)) := List.perm_middle
    obtain ⟨ys, p, q⟩ := ih (entries := xs ++ zs)
      (((move.map Prod.fst).symm.trans h).cons_inv)
    exact ⟨a :: ys, (p.cons a).trans (move.map Prod.snd).symm,
      move.trans (q.cons (k, a))⟩

/-- For every {name}`Valid` group and list of entries, {name}`Realizes`
holds exactly when some permutation of its pool, zipped with the slots
and preceded by the pins, is a permutation of the entries.
Proof sketch: reorder each matching by key. Conversely the invariant
makes both projections of every such pairing exact. -/
theorem Valid.realizes_iff (h : s.Valid) :
    s.Realizes entries ↔ ∃ ys, ys.Perm s.pool ∧ entries.Perm (s.pins ++ s.slots.zip ys) := by
  constructor
  · rintro ⟨rest, p, keys, values⟩
    obtain ⟨ys, q, sorted⟩ := reorder keys
    exact ⟨ys, q.trans values, p.trans (sorted.append_left _)⟩
  · rintro ⟨ys, p, q⟩
    have e := h.1.trans p.length_eq.symm
    refine ⟨_, q, ?_, ?_⟩
    · rw [List.map_fst_zip (Nat.le_of_eq e)]
    · rwa [List.map_snd_zip (Nat.le_of_eq e.symm)]

/-- For every {name}`Valid` assignment, the first components of any
entries satisfying {name}`Realizes` are distinct. Proof sketch: the combined
list of pinned and free keys is a permutation of the key projection. -/
theorem Valid.distinct (h : s.Valid) (he : s.Realizes entries) :
    (entries.map Prod.fst).Nodup := by
  obtain ⟨_, p, keys, _⟩ := he
  apply (p.map Prod.fst).nodup_iff.mpr
  rw [List.map_append]
  exact (keys.append_left _).nodup_iff.mpr h.2

variable [DecidableEq α] {k : Nat} {a : α}

/-- For every {name}`Valid` assignment, key and payload, if
{name}`Assignment.pin` returns some assignment, that assignment is
{name}`Valid`. A failed pin imposes no obligation. Proof sketch: each residual list loses
one element and a slot moves to the front of the combined list. -/
theorem Valid.pin {t : Assignment α} (h : s.Valid) (hp : s.pin k a = some t) :
    t.Valid := by
  unfold Assignment.pin at hp
  split at hp
  · cases hp
    exact h
  split at hp
  · rename_i hmem
    cases hp
    constructor
    · simp [List.length_erase_of_mem hmem.1, List.length_erase_of_mem hmem.2, h.1]
    · exact (((List.perm_cons_erase hmem.1).append_left (s.pins.map Prod.fst)).trans
        List.perm_middle).nodup_iff.mp h.2
  · contradiction

/-- For every key and value, {name}`pin` satisfies
{name}`Core.Representation.Restricts`. For any input and table, some
successful result represents the table exactly when the input represents
it and it contains that pair. Failure leaves no such table.
Proof sketch: reinsert a newly pinned pair into the free matching for
soundness. For completeness, move its occurrence to the front of the
matching and cancel it from both projections. -/
theorem restricts_pin (k : Nat) (a : α) :
    representation.Restricts (fun s t => s.pin k a = some t)
      (fun entries => (k, a) ∈ entries) := by
  unfold Core.Representation.Restricts
  intro s entries
  unfold Core.Representation.frontier
  change (∃ t, s.pin k a = some t ∧ t.Realizes entries) ↔
    s.Realizes entries ∧ (k, a) ∈ entries
  unfold pin
  split
  · rename_i old
    simp only [Option.some.injEq]
    constructor
    case mpr => exact fun h => ⟨_, rfl, h.1⟩
    rintro ⟨_, rfl, h⟩
    refine ⟨h, ?_⟩
    obtain ⟨_, p, _⟩ := h
    exact p.mem_iff.mpr (List.mem_append_left _ old)
  · rename_i newPin
    constructor
    · rintro ⟨t, ht, rest, p, keys, values⟩
      split at ht
      · rename_i h
        cases ht
        refine ⟨⟨(k, a) :: rest, p.trans List.perm_middle.symm, ?_, ?_⟩,
          p.mem_iff.mpr (.head _)⟩
        · exact (keys.cons k).trans (List.perm_cons_erase h.1).symm
        · exact (values.cons a).trans (List.perm_cons_erase h.2).symm
      · contradiction
    · rintro ⟨⟨rest, p, keys, values⟩, seen⟩
      have hr := (List.mem_append.mp (p.mem_iff.mp seen)).resolve_left newPin
      have hk := keys.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hr)
      have ha := values.mem_iff.mp (List.mem_map_of_mem (f := Prod.snd) hr)
      rw [ite_eq_left ⟨hk, ha⟩]
      have move := List.perm_cons_erase hr
      refine ⟨_, rfl, rest.erase (k, a),
        (p.trans (move.append_left _)).trans List.perm_middle, ?_, ?_⟩
      · exact (((move.map Prod.fst).symm.trans keys).trans (List.perm_cons_erase hk)).cons_inv
      · exact (((move.map Prod.snd).symm.trans values).trans (List.perm_cons_erase ha)).cons_inv

/-- For every key and acceptance test, {name}`probe` satisfies
{name}`Core.Representation.Restricts`. For any input and table, at least
one returned assignment represents the table exactly when the input
represents it and some row at that key passes the test.
Proof sketch: expand the filter and use the exact restriction for a
single pin. Each successful pin came from that slot or the pool. -/
theorem restricts_probe (k : Nat) (accept : α → Bool) :
    representation.Restricts (fun s t => t ∈ s.probe k accept)
      (fun entries => ∃ a, (k, a) ∈ entries ∧ accept a = true) := by
  unfold Core.Representation.Restricts Core.Representation.frontier
  intro s entries
  change (∃ t, t ∈ s.probe k accept ∧ t.Realizes entries) ↔
    s.Realizes entries ∧ ∃ a, (k, a) ∈ entries ∧ accept a = true
  simp only [probe, List.mem_filterMap, List.mem_eraseDups, List.mem_filter]
  constructor
  · rintro ⟨t, ⟨a, ⟨_, ok⟩, pinned⟩, he⟩
    obtain ⟨hs, mem⟩ := (restricts_pin k a s entries).mp ⟨t, pinned, he⟩
    exact ⟨hs, a, mem, ok⟩
  · rintro ⟨hs, a, mem, ok⟩
    obtain ⟨t, pinned, he⟩ := (restricts_pin k a s entries).mpr ⟨hs, mem⟩
    refine ⟨t, ⟨a, ⟨?_, ok⟩, pinned⟩, he⟩
    change s.pin k a = some t at pinned
    unfold pin at pinned
    split at pinned
    · rename_i old
      have h : a ∈ (s.pins.filter fun p => p.1 == k).map Prod.snd :=
        List.mem_map.mpr ⟨(k, a), List.mem_filter.mpr ⟨old, by simp⟩, rfl⟩
      split
      · exact List.mem_append_right _ h
      · exact h
    · split at pinned
      · rename_i free
        rw [ite_eq_left free.1]
        exact List.mem_append_left _ free.2
      · contradiction

/-- For every assignment, key and payload, if {name}`pin` returns some
assignment, its {name}`pins` contain that pair. Failure imposes no obligation. Proof sketch: the
pair is either already pinned or added as the newest pin. -/
theorem mem_pins {t : Assignment α} (hp : s.pin k a = some t) : (k, a) ∈ t.pins := by
  unfold pin at hp
  split at hp
  · cases hp
    assumption
  split at hp
  · cases hp
    exact .head _
  contradiction

/-- There is a list of other pairs such that the input permutes
the given key and old payload followed by that list. When the replacement
is {name}`Option.some`, the output permutes the same key with the new
payload followed by the list. For {name}`Option.none`, the output permutes
just the list. -/
def Edit (k : Nat) (old : α) (value : Option α) (before after : List (Nat × α)) : Prop :=
  ∃ rest, before.Perm ((k, old) :: rest) ∧ after.Perm ((value.map (k, ·)).toList ++ rest)

/-- For every key, old payload and optional replacement, {name}`edit`
satisfies {name}`Core.Representation.Exact`. For each assignment the
tables represented by successful results are exactly the outputs of
{name}`Edit` on its represented tables. Failure means no such output.
Proof sketch: separate the pinned pair from each completion, then replace
its prefix. In the converse direction cancel the old pair to identify
the untouched rows. -/
theorem exact_edit (k : Nat) (old : α) (value : Option α) :
    representation.Exact representation (fun s t => s.edit k old value = some t)
      (Edit k old value) := by
  unfold Core.Representation.Exact Core.Representation.frontier
  intro s
  funext after
  apply propext
  change (∃ t, s.edit k old value = some t ∧ t.Realizes after) ↔
    ∃ before, s.Realizes before ∧ Edit k old value before after
  constructor
  · rintro ⟨t, h, rest, p, keys, values⟩
    cases hp : s.pin k old with
    | none => simp [edit, hp] at h
    | some u =>
      simp [edit, hp] at h
      subst t
      have move := (List.perm_cons_erase (mem_pins hp)).append_right rest
      refine ⟨u.pins ++ rest,
        ((restricts_pin k old s _).mp ⟨u, hp, rest, .refl _, keys, values⟩).1,
        u.pins.erase (k, old) ++ rest, move, ?_⟩
      rw [← List.append_assoc]
      exact p
  · rintro ⟨before, h, tail, pre, post⟩
    obtain ⟨t, hp, rest, p, keys, values⟩ := (restricts_pin k old s before).mpr
      ⟨h, pre.mem_iff.mpr (.head _)⟩
    change s.pin k old = some t at hp
    have move := (List.perm_cons_erase (mem_pins hp)).append_right rest
    have untouched : tail.Perm (t.pins.erase (k, old) ++ rest) :=
      (pre.symm.trans (p.trans move)).cons_inv
    unfold edit
    rw [hp]
    refine ⟨_, rfl, rest, ?_, keys, values⟩
    simpa only [List.append_assoc] using post.trans (untouched.append_left _)

/-- For every {name}`Valid` assignment, key, old payload and optional
replacement, if {name}`Assignment.edit` returns some assignment it is
{name}`Valid`. Failure imposes no obligation. Proof sketch:
move the old key to the front of the distinct key list. An update
retains that key and a deletion leaves only the tail. -/
theorem Valid.edit {value : Option α} {t : Assignment α} (h : s.Valid)
    (he : s.edit k a value = some t) : t.Valid := by
  cases hp : s.pin k a with
  | none => simp [Assignment.edit, hp] at he
  | some u =>
    simp [Assignment.edit, hp] at he
    subst t
    have hu := h.pin hp
    have move := ((List.perm_cons_erase (mem_pins hp)).map Prod.fst).append_right u.slots
    have nd : (k :: ((u.pins.erase (k, a)).map Prod.fst ++ u.slots)).Nodup :=
      move.nodup_iff.mp hu.2
    refine ⟨hu.1, ?_⟩
    cases value
    · exact (List.nodup_cons.mp nd).2
    · exact nd

end Belay.Sqlite.Model.Bags.Assignment
