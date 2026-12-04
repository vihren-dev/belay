set_option doc.verso true

/-!
# Entries keyed by a part of each item

The certificate of a group keys its choices by a call or by a position
({lit}`GroupCertificate`), and a step of the group keeps one choice for each call or position in
list order. {lit}`keyedEntries key entry items` turns the list into the keyed entries, and
{lit}`lookup_keyedEntries` reads each entry back when the keys are distinct. The other lemmas
give the distinct keys of the calls ({lit}`nodup_eraseDups`) and of the positions.
-/

namespace Belay.Sqlite.Model.Resolved

variable {α K V : Type}

/-- The entries of the items of {lit}`items` that have an entry: the key {lit}`key item` with the
value {lit}`entry item`, in list order. An item whose entry is
{lean}`(none : Option Nat)` has no entry. -/
def keyedEntries (key : α → K) (entry : α → Option V) (items : List α) : List (K × V) :=
  items.filterMap fun item => (entry item).map (key item, ·)

/-- For all functions {lit}`key` and {lit}`entry`, list {lit}`items`, key {lit}`k` and value
{lit}`v`: the pair of {lit}`k` and {lit}`v` is an entry of the items if and only if an item of
{lit}`items` has the key {lit}`k` and the entry {lit}`v`.
Proof sketch: the membership in {name}`List.filterMap` and the image of an option. -/
theorem mem_keyedEntries {key : α → K} {entry : α → Option V} {items : List α} {k : K} {v : V} :
    (k, v) ∈ keyedEntries key entry items ↔ ∃ item ∈ items, key item = k ∧ entry item = some v := by
  simp only [keyedEntries, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨item, member, v', e, rfl, rfl⟩
    exact ⟨item, member, rfl, e⟩
  · rintro ⟨item, member, rfl, e⟩
    exact ⟨item, member, v, e, rfl, rfl⟩

/-- For all functions {lit}`key` and {lit}`entry`, list {lit}`items` and key {lit}`k` that no item
of {lit}`items` has: the entries have no value for {lit}`k`.
Proof sketch: each entry has the key of an item, and no item has {lit}`k`, so no entry matches. -/
theorem lookup_keyedEntries_none [BEq K] [LawfulBEq K] {key : α → K} {entry : α → Option V}
    {items : List α} {k : K} (absent : k ∉ items.map key) :
    (keyedEntries key entry items).lookup k = none := by
  rw [List.lookup_eq_none_iff]
  rintro ⟨k', v⟩ member
  obtain ⟨item, itemMember, rfl, _⟩ := mem_keyedEntries.mp member
  have differ : k ≠ key item := fun e => absent (by rw [e]; exact List.mem_map_of_mem itemMember)
  simpa [bne_iff_ne] using differ

/-- For all functions {lit}`key` and {lit}`entry` and each list {lit}`items` whose keys are
distinct, and each item of {lit}`items`: the value of its key in the entries is its entry, or no
value when its entry is {lean}`(none : Option Nat)`. Other proofs use it to read a choice of a
certificate back. Proof sketch: induction on {lit}`items`; the first item has the only entry of
its key, and the key of each later item differs from the first key. -/
theorem lookup_keyedEntries [BEq K] [LawfulBEq K] {key : α → K} {entry : α → Option V} :
    ∀ {items : List α}, (items.map key).Nodup → ∀ {item : α}, item ∈ items →
      (keyedEntries key entry items).lookup (key item) = entry item
  | [], _, _, member => nomatch member
  | first :: rest, nodup, item, member => by
    rw [List.map_cons, List.nodup_cons] at nodup
    have later : ∀ {other}, other ∈ rest → key other ≠ key first :=
      fun m e => nodup.1 (e ▸ List.mem_map_of_mem m)
    rcases List.mem_cons.mp member with rfl | m
    · simp only [keyedEntries, List.filterMap_cons]
      cases e : entry item with
      | none => exact lookup_keyedEntries_none nodup.1
      | some v => simp
    · have tail := lookup_keyedEntries (entry := entry) nodup.2 m
      have skip : (key item == key first) = false := by simpa using later m
      simp only [keyedEntries, List.filterMap_cons] at tail ⊢
      cases entry first with
      | none => exact tail
      | some v => simpa [List.lookup_cons, skip] using tail

/-- For each list {lit}`keys`, key {lit}`k` of the list and function {lit}`f`: the value of
{lit}`k` in the pairs of each key with its value under {lit}`f` is {lit}`f k`. The keys need not
be distinct.
Proof sketch: induction on the keys; the first key that is equal to {lit}`k` gives {lit}`f` of
it. -/
theorem lookup_zip_map [BEq K] [LawfulBEq K] (f : K → V) :
    ∀ {keys : List K} {k : K}, k ∈ keys → (keys.zip (keys.map f)).lookup k = some (f k)
  | [], _, member => nomatch member
  | first :: rest, k, member => by
    by_cases e : k = first
    · subst e
      simp
    · have m : k ∈ rest := (List.mem_cons.mp member).resolve_left e
      have skip : (k == first) = false := by simpa using e
      simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons, skip]
      exact lookup_zip_map f m

/-- For each list {lit}`l`: the list without duplicates ({name}`List.eraseDups`) has no value
twice. Proof sketch: induction on the length; the first value stays, and the rest of the list is
the rest without that value. -/
theorem nodup_eraseDups [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | first :: rest => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun member => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at member
    simp at member
termination_by l => l.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- For each list {lit}`l`, list {lit}`choices` at least as long as {lit}`l` and start
{lit}`n`: the positions of the pairs of the items of {lit}`l` at their positions from {lit}`n`
with the choices are distinct.
Proof sketch: the zip keeps all positions because the choices are not shorter, and the positions
are a range. -/
theorem nodup_zipIdx_zip_positions {β : Type} (l : List α) (choices : List β) (n : Nat)
    (length : l.length ≤ choices.length) :
    (((l.zipIdx n).zip choices).map fun item => item.1.2).Nodup := by
  have fst : ((l.zipIdx n).zip choices).map Prod.fst = l.zipIdx n :=
    List.map_fst_zip (by simpa using length)
  have := congrArg (List.map Prod.snd) fst
  simp only [List.map_map, List.zipIdx_map_snd] at this
  rw [show (fun item : (α × Nat) × β => item.1.2) = Prod.snd ∘ Prod.fst from rfl, this]
  exact List.nodup_range'

/-- For each list of pairs {lit}`l`, key {lit}`k` and value {lit}`v` such that the lookup of
{lit}`k` in {lit}`l` gives {lit}`v`: the pair of {lit}`k` and {lit}`v` is a member of {lit}`l`.
Proof sketch: {name}`List.lookup_eq_some_iff` gives an entry of {lit}`l` whose key is equal to
{lit}`k` and whose value is {lit}`v`. -/
theorem mem_of_lookup_eq_some [BEq K] [LawfulBEq K] {l : List (K × V)} {k : K} {v : V}
    (found : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

/-- For each list {lit}`xs`, item {lit}`x` and position {lit}`i` such that the pair of {lit}`x`
and {lit}`i` is a member of the items with their positions ({name}`List.zipIdx`): the item of
{lit}`xs` at {lit}`i` is {lit}`x`.
Proof sketch: {name}`List.mem_zipIdx'` gives the bound and the item at the position. -/
theorem getElem?_of_mem_zipIdx {xs : List α} {x : α} {i : Nat} (member : (x, i) ∈ xs.zipIdx) :
    xs[i]? = some x := by
  obtain ⟨lt, e⟩ := List.mem_zipIdx' member
  rw [List.getElem?_eq_getElem lt, e]

/-- For each function {lit}`g` and all lists {lit}`xs` and {lit}`cs` of the same length such
that {lit}`g x` is {lit}`c` for each pair of an item {lit}`x` of {lit}`xs` and the
item {lit}`c` of {lit}`cs` at its position: the image of {lit}`xs` under {lit}`g` is {lit}`cs`.
Proof sketch: induction on the two lists, with the hypothesis on the first pair. -/
theorem map_eq_of_pointwise {β : Type} (g : α → β) :
    ∀ (xs : List α) (cs : List β), xs.length = cs.length →
      (∀ p ∈ xs.zip cs, g p.1 = p.2) → xs.map g = cs
  | [], [], _, _ => rfl
  | x :: xs, c :: cs, length, same => by
    rw [List.map_cons, same (x, c) (by simp),
      map_eq_of_pointwise g xs cs (by simpa using length) fun p m => same p (by simp [m])]

/-- For all lists {lit}`xs` and {lit}`cs` of the same length and functions {lit}`f` and
{lit}`g` such that, for each pair of an item {lit}`x` of {lit}`xs` and the item {lit}`c` of
{lit}`cs` at its position, {lit}`f x (g x)` is {lit}`f x c`: the list of {lit}`f` of each item
with its image under {lit}`g` is the list of {lit}`f` of each item with its item of {lit}`cs`.
Proof sketch: induction on the two lists, with the hypothesis on the first pair. -/
theorem zipWith_map_eq_of_pointwise {β δ : Type} (f : α → β → δ) (g : α → β) :
    ∀ (xs : List α) (cs : List β), xs.length = cs.length →
      (∀ p ∈ xs.zip cs, f p.1 (g p.1) = f p.1 p.2) →
      List.zipWith f xs (xs.map g) = List.zipWith f xs cs
  | [], [], _, _ => rfl
  | x :: xs, c :: cs, length, same => by
    rw [List.map_cons, List.zipWith_cons_cons, List.zipWith_cons_cons, same (x, c) (by simp),
      zipWith_map_eq_of_pointwise f g xs cs (by simpa using length)
        fun p m => same p (by simp [m])]

end Belay.Sqlite.Model.Resolved
