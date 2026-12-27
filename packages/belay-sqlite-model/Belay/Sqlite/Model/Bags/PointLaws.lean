module

public import Belay.Sqlite.Model.Bags.Point
public import Belay.Sqlite.Model.Bags.AssignmentLaws
import all Belay.Sqlite.Model.Bags.AssignmentLaws

public section

set_option doc.verso true

/-! Point reads commute with concretization. -/

namespace Belay.Sqlite.Model.Bags.Assignment

variable {α : Type} {s : Assignment α} {entries : List (Nat × α)} {k : Nat}

/-- For entries {lit}`entries` and key {lit}`k`, a reply of {lit}`none`
holds when {lit}`k` does not occur in the first components of the entries.
A reply of {lit}`some a` holds when the entries contain {lit}`(k, a)`. -/
def Answer (entries : List (Nat × α)) (k : Nat) : Option α → Prop
  | none => k ∉ entries.map Prod.fst
  | some a => (k, a) ∈ entries

/-- For every group {lit}`s` and list {lit}`entries`, if {name}`Realizes`
holds for them, the first components of the entries permute the list that
{name}`keys` gives for the group. Other lists have no obligation.
Map the decomposition to the first components and permute the residual slots. -/
theorem Realizes.keys_perm (h : s.Realizes entries) :
    (entries.map Prod.fst).Perm s.keys := by
  obtain ⟨_, p, hk, _⟩ := h
  exact (p.map Prod.fst).trans (by rw [List.map_append]; exact hk.append_left _)

/-- For every assignment and two lists of entries, if the first list
satisfies {name}`Realizes` and the second permutes the first, the second
also satisfies {name}`Realizes`. Proof sketch: compose the permutation
with the decomposition into pins and remaining pairs. -/
theorem Realizes.perm {other : List (Nat × α)} (h : s.Realizes entries)
    (reorder : other.Perm entries) : s.Realizes other := by
  obtain ⟨rest, p, keys, values⟩ := h
  exact ⟨rest, reorder.trans p, keys, values⟩

/-- For any concrete entries with distinct keys, two replies at the
same key agree, including absence. Proof sketch: a present entry
contradicts absence. Two present entries have equal indices by
distinctness of the projected keys. -/
theorem Answer.unique {left right : Option α} (distinct : (entries.map Prod.fst).Nodup)
    (a : Answer entries k left) (b : Answer entries k right) : left = right := by
  cases left <;> cases right <;> simp only [Answer] at a b
  · rfl
  · exact False.elim (a (List.mem_map_of_mem (f := Prod.fst) b))
  · exact False.elim (b (List.mem_map_of_mem (f := Prod.fst) a))
  · obtain ⟨i, hi, ha⟩ := List.mem_iff_getElem.mp a
    obtain ⟨j, hj, hb⟩ := List.mem_iff_getElem.mp b
    have eq : i = j := distinct.getElem_inj (hi := by simpa) (hj := by simpa) |>.mp
      (by simp [ha, hb])
    subst j
    simp_all

/-- Every list of entries gives at least one {name}`Answer` at every key, including
absence. Proof sketch: a key in the projection has a corresponding entry. -/
theorem Answer.exists_for {α : Type} (rows : List (Nat × α)) (k : Nat) :
    ∃ a, Answer rows k a := by
  by_cases existsKey : k ∈ rows.map Prod.fst
  · obtain ⟨⟨j, a⟩, mem, rfl⟩ := List.mem_map.mp existsKey
    exact ⟨some a, mem⟩
  · exact ⟨none, existsKey⟩

/-- For distinct keys and an {name}`Answer` at the given key, filtering the entries
by that key yields exactly the answer paired with the key, or an empty list
for absence. Proof sketch: at the matching head, uniqueness determines
the answer and excludes a second match. Otherwise recurse on the tail. -/
theorem Answer.filter_at_key {α : Type} {rows : List (Nat × α)} {k : Nat} {answer : Option α}
    (h : Answer rows k answer) (distinct : (rows.map Prod.fst).Nodup) :
    rows.filter (fun p => p.1 == k) = answer.toList.map (fun x => (k, x)) := by
  induction rows with
  | nil => cases answer <;> simp [Answer] at *
  | cons p rows ih =>
    obtain ⟨j, v⟩ := p
    have nd := List.nodup_cons.mp distinct
    by_cases same : j = k
    · subst j
      have actual : Answer ((k, v) :: rows) k (some v) := by simp [Answer]
      have eq := h.unique distinct actual
      subst answer
      have absent : rows.filter (fun p => p.1 == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a mem eq
        exact nd.1 (List.mem_map.mpr ⟨a, mem, eq_of_beq eq⟩)
      simp [absent]
    · have tail : Answer rows k answer := by
        cases answer <;> simp [Answer, Ne.symm same] at h ⊢ <;> exact h
      simp [same, ih tail nd.2]

variable [DecidableEq α]

/-- For any group {lit}`s` that satisfies {name}`Valid`, any key {lit}`k`
and any reply {lit}`o`, the reply belongs to {name}`answers` at that key
exactly when some list {lit}`rows` satisfies both {name}`Realizes` for the
group and {name}`Answer` for that key and reply. The theorem requires
nothing of an invalid group. Proof sketch: for a free key, pin one occurrence and take the sample of
the remaining group. For a missing key use the original sample. -/
theorem Valid.answers_iff (hs : s.Valid) (k : Nat) (o : Option α) :
    o ∈ s.answers k ↔ ∃ rows, s.Realizes rows ∧ Answer rows k o := by
  cases o with
  | none =>
    constructor
    · intro seen
      refine ⟨_, hs.sample, ?_⟩
      simp only [Answer, hs.sample.keys_perm.mem_iff]
      intro hk
      simp [answers, hk] at seen
    · rintro ⟨rows, h, out⟩
      simp only [Answer, h.keys_perm.mem_iff] at out
      simp [answers, out]
  | some a =>
    constructor
    · intro seen
      have hp : ∃ t, s.pin k a = some t := by
        unfold answers at seen
        split at seen
        · simp only [List.mem_map, Option.some.injEq, exists_eq_right] at seen
          have either : (k, a) ∈ s.pins ∨ (k ∈ s.slots ∧ a ∈ s.pool) := by
            split at seen <;> simp [List.mem_map, List.mem_filter, Prod.exists] at seen <;> grind
          unfold Assignment.pin
          split <;> simp_all
        · simp at seen
      obtain ⟨t, pin⟩ := hp
      exact ⟨t.sample, (restricts_pin k a s t.sample).mp ⟨t, pin, (hs.pin pin).sample⟩⟩
    · rintro ⟨rows, h, mem⟩
      change (k, a) ∈ rows at mem
      have hk : k ∈ s.keys := h.keys_perm.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem)
      rw [answers, ite_eq_left hk]
      obtain ⟨rest, p, keys, values⟩ := h
      apply List.mem_map_of_mem
      rcases List.mem_append.mp (p.mem_iff.mp mem) with old | free
      · have fixed : a ∈ (s.pins.filter fun p => p.1 == k).map Prod.snd :=
          List.mem_map.mpr ⟨(k, a), List.mem_filter.mpr ⟨old, by simp⟩, rfl⟩
        split <;> simp [fixed]
      · rw [ite_eq_left (keys.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) free))]
        exact List.mem_append_left _ (values.mem_iff.mp (List.mem_map_of_mem (f := Prod.snd) free))

/-- For a valid assignment and a possible answer, retaining the group
on absence or pinning the payload on presence represents exactly the
layouts with that answer. Proof sketch: every realization has the same
key set, and {name}`restricts_pin` characterizes all successful pins. -/
theorem Valid.after_answer {t : Assignment α} (hs : s.Valid) (k : Nat)
    (answer : Option α) (possible : answer ∈ s.answers k)
    (ok : (match answer with | none => some s | some a => s.pin k a) = some t)
    (rows : List (Nat × α)) :
    t.Realizes rows ↔ s.Realizes rows ∧ Answer rows k answer := by
  cases answer with
  | none =>
    change some s = some t at ok
    cases ok
    obtain ⟨_, layout, absent⟩ := (hs.answers_iff k none).mp possible
    refine ⟨fun h => ⟨h, fun found => ?_⟩, And.left⟩
    exact absent (layout.keys_perm.mem_iff.mpr (h.keys_perm.mem_iff.mp found))
  | some value =>
    change s.pin k value = some t at ok
    have exactPin := restricts_pin k value s rows
    change (∃ u, s.pin k value = some u ∧ u.Realizes rows) ↔
      s.Realizes rows ∧ (k, value) ∈ rows at exactPin
    simpa [ok, Answer] using exactPin

/-- For every key {lit}`k` and predicate {lit}`accept`, {name}`observe`
satisfies {name}`Core.Representation.Restricts` for {name}`representation`.
For every assignment and list of entries, some returned assignment
represents the entries exactly when the original assignment represents
them and some reply {lit}`o` satisfies {name}`Answer` at the key and passes
the predicate. A present key reduces to
the probe law. An absent key has the single reply {lit}`none`. -/
theorem restricts_observe (k : Nat) (accept : Option α → Bool) :
    representation.Restricts (fun s t => t ∈ s.observe k accept)
      (fun rows => ∃ o, Answer rows k o ∧ accept o = true) := by
  unfold Core.Representation.Restricts Core.Representation.frontier
  intro s rows
  change (∃ t, t ∈ s.observe k accept ∧ t.Realizes rows) ↔
    s.Realizes rows ∧ ∃ o, Answer rows k o ∧ accept o = true
  unfold observe
  split
  · rename_i here
    have exactProbe := restricts_probe k (fun a => accept (some a)) s rows
    constructor
    · intro seen
      obtain ⟨h, a, member, ok⟩ := exactProbe.mp seen
      exact ⟨h, some a, member, ok⟩
    · rintro ⟨h, _ | a, answer, ok⟩
      · exact False.elim (answer (h.keys_perm.mem_iff.mpr here))
      · exact exactProbe.mpr ⟨h, a, answer, ok⟩
  · rename_i missing
    constructor
    · split
      · rename_i ok
        rintro ⟨t, seen, h⟩
        simp only [List.mem_singleton] at seen
        subst t
        exact ⟨h, none, fun hh => missing (h.keys_perm.mem_iff.mp hh), ok⟩
      · simp
    · rintro ⟨h, _ | a, answer, ok⟩
      · exact ⟨s, by simp [ok], h⟩
      · exact False.elim (missing (h.keys_perm.mem_iff.mp
          (List.mem_map_of_mem (f := Prod.fst) (show (k, a) ∈ rows from answer))))

/-- For any group satisfying {name}`Valid`, key and predicate,
every group that {name}`observe` returns satisfies {name}`Valid`.
An invalid input or an empty result imposes no obligation. An absent read keeps the group or
rejects it. A present read retains only successful pins. -/
theorem Valid.observe (hs : s.Valid) (k : Nat) (accept : Option α → Bool)
    {t : Assignment α} (member : t ∈ s.observe k accept) : t.Valid := by
  unfold Assignment.observe at member
  split at member
  · unfold Assignment.probe at member
    obtain ⟨_, _, pinned⟩ := List.mem_filterMap.mp member
    exact hs.pin pinned
  · split at member
    · simp only [List.mem_singleton] at member
      exact member.symm ▸ hs
    · contradiction

/-- For any valid assignment, exact observation and surviving group,
a repeated read at the same key has precisely the observed reply.
Proof sketch: restriction gives the previous observation in each
surviving layout. Distinct keys force the next answer to agree.
The surviving group's sample witnesses existence. -/
theorem Valid.repeat_iff (hs : s.Valid) (k : Nat) (expected : Option α)
    {t : Assignment α} (member : t ∈ s.observe k (fun o => decide (o = expected)))
    (reply : Option α) : reply ∈ t.answers k ↔ reply = expected := by
  have ht := hs.observe k _ member
  have prior : ∀ rows, t.Realizes rows → Answer rows k expected := by
    intro rows matchRows
    obtain ⟨_, value, answer, accepted⟩ :=
      (restricts_observe k (fun o => decide (o = expected)) s rows).mp ⟨t, member, matchRows⟩
    exact of_decide_eq_true accepted ▸ answer
  rw [ht.answers_iff]
  constructor
  · rintro ⟨rows, valid, answer⟩
    exact Answer.unique (ht.distinct valid) answer (prior rows valid)
  · rintro rfl
    exact ⟨_, ht.sample, prior _ ht.sample⟩

end Belay.Sqlite.Model.Bags.Assignment
