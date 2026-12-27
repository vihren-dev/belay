module

public import Belay.Sqlite.Model.Bags.PairPrefix
import Belay.Sqlite.Model.Bags.PrefixLaws
import all Belay.Sqlite.Model.Bags.PairPrefix
import all Belay.Sqlite.Model.Bags.Prefix
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! A changed prefix certifies two observable results. A failed search
certifies agreement for every arrangement. -/

namespace Belay.Sqlite.Model.Bags.Ranked
variable {α : Type} [DecidableEq α]

/-- For every group, an unsuccessful search for a different head implies
that the group is fixed. Proof sketch: an empty group is fixed, and
otherwise every element must equal the head. -/
private theorem uniform_of_none (xs : List α)
    (miss : (xs.head?.bind fun x => xs.find? fun y => decide (y ≠ x)) = none) :
    fixedGroup (Bag.ofList xs) = true := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    change xs.all (fun y => decide (y = a)) = true
    simp only [List.head?_cons, Option.bind_some, List.find?_eq_none] at miss
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x h
    simpa using miss x (List.mem_cons_of_mem _ h)

/-- For a successful search, moving the selected occurrence to the front
preserves the group and changes every positive-length prefix, whatever
suffix follows the group. Proof sketch: erase that occurrence once and
compare the two heads. -/
private theorem different_of_some (xs : List α) (y : α)
    (found : (xs.head?.bind fun x => xs.find? fun z => decide (z ≠ x)) = some y)
    (tail : List α) (n : Nat) :
    (y :: xs.erase y).Perm xs ∧
      (xs ++ tail).take (n+1) ≠ ((y :: xs.erase y) ++ tail).take (n+1) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change (x :: xs).find? (fun z => decide (z ≠ x)) = some y at found
    have test := List.find?_some found
    have ne : y ≠ x := of_decide_eq_true test
    exact ⟨(List.perm_cons_erase (List.mem_of_find?_eq_some found)).symm,
      fun eq => ne (List.cons.inj eq).1.symm⟩

/-- For every already visited prefix, remaining ranking, valid suffix and
count, searching from the prefix length either proves uniqueness on
the suffix or yields a list with the same visited prefix followed by an
arranged suffix whose observed prefix differs.

Proof sketch: induct over the remaining groups. Zero rows require no
search. Uniform groups can be cancelled from both prefixes, decreasing
the count by their size. Otherwise move a different member to the front
of its group. Even if the new member was outside the requested prefix,
the move makes it visible. -/
private theorem changeGroup_spec (r : Ranked α) (before xs : List α) (n : Nat)
    (valid : r.arrange xs) :
    match changeGroup (before ++ xs) r xs before.length n with
    | none => r.uniquePrefix n = true
    | some result => ∃ ys, result = before ++ ys ∧ r.arrange ys ∧ xs.take n ≠ ys.take n := by
  induction r generalizing before xs n with
  | nil => rfl
  | cons g gs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨group, head, tail, rest, rfl⟩ := valid
      have len : group.length = g.card := congrArg Bag.card (Bag.arrange_apply .. |>.mp head)
      simp only [changeGroup, uniquePrefix, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte,
        List.take_left' len, List.drop_left' len, List.take_left]
      cases miss : (group.head?.bind fun x => group.find? fun y => decide (y ≠ x)) with
      | none =>
        have fixed := uniform_of_none group miss
        rw [(Bag.arrange_apply ..).mp head] at fixed
        have next := ih (before ++ group) tail (n + 1 - g.card) rest
        simp only [List.length_append, len, List.append_assoc] at next
        cases eq : changeGroup (before ++ (group ++ tail)) gs tail (before.length + g.card)
            (n + 1 - g.card) <;> rw [eq] at next
        · simp [fixed, next]
        obtain ⟨ys, paired, ok, diff⟩ := next
        refine ⟨group ++ ys, paired, ⟨_, head, _, ok, rfl⟩, ?_⟩
        rw [List.take_append, List.take_append, len]
        exact fun eq => diff (List.append_cancel_left eq)
      | some y =>
        obtain ⟨perm, diff⟩ := different_of_some group y miss tail n
        refine ⟨(y :: group.erase y) ++ tail, List.append_assoc .., ⟨_, ?_, _, rest, rfl⟩, diff⟩
        exact (Bag.ofList_eq_iff.mpr perm).trans ((Bag.arrange_apply ..).mp head)

/-- For every valid full sample and count, each result returned by
{name}`otherPrefix` is a full arrangement with a distinct prefix at
that count. Invalid samples and absence of a witness give no conclusion.
Proof sketch: specialize {name}`changeGroup_spec` to an empty prefix. -/
theorem otherPrefix_sound {r : Ranked α} {sample other : List α} {n : Nat}
    (valid : r.arrange sample) (found : r.otherPrefix sample n = some other) :
    r.arrange other ∧ sample.take n ≠ other.take n := by
  have spec := changeGroup_spec r [] sample n valid
  unfold otherPrefix at found
  rw [List.nil_append, List.length_nil, found] at spec
  obtain ⟨ys, eq, ok, diff⟩ := spec
  rw [eq, List.nil_append]
  exact ⟨ok, diff⟩

/-- For every ranking, valid sample and count, {name}`otherPrefix`
returns none exactly
when {name}`uniquePrefix` is true. This includes zero rows and empty
rankings. Invalid samples give no guarantee.
Proof sketch: a miss gives uniqueness by {name}`changeGroup_spec`.
Conversely {name}`uniquePrefix_iff` excludes every different prefix. -/
theorem otherPrefix_none_iff {r : Ranked α} {sample : List α}
    (valid : r.arrange sample) (n : Nat) :
    r.otherPrefix sample n = none ↔ r.uniquePrefix n = true := by
  constructor
  · intro miss
    have spec := changeGroup_spec r [] sample n valid
    unfold otherPrefix at miss
    rw [List.nil_append, List.length_nil, miss] at spec
    exact spec
  · intro unique
    cases found : r.otherPrefix sample n with
    | none => rfl
    | some ys =>
      obtain ⟨ok, diff⟩ := otherPrefix_sound valid found
      exact (diff ((r.uniquePrefix_iff n).mp unique sample ys valid ok)).elim

/-- For every ranking, valid sample and count, {name}`otherPrefix`
supplies a second witness
exactly when {name}`uniquePrefix` is false. Invalid samples give no
guarantee. Proof sketch: negate the
equivalence for an absent result. -/
theorem otherPrefix_isSome_iff {r : Ranked α} {sample : List α}
    (valid : r.arrange sample) (n : Nat) :
    (r.otherPrefix sample n).isSome = true ↔ r.uniquePrefix n = false := by
  simp [Option.isSome_iff_ne_none, otherPrefix_none_iff valid]

/-- For every ranking, valid full sample and count, {name}`otherPrefix`
supplies
a second full arrangement differing on the prefix exactly when
{name}`uniquePrefix` is false. Counts larger than the sample compare
the complete lists. Invalid samples give no guarantee. Proof sketch: apply {name}`otherPrefix_isSome_iff`
and certify the returned rows with {name}`otherPrefix_sound`. -/
theorem otherPrefix_exists_iff {r : Ranked α} {sample : List α}
    (valid : r.arrange sample) (n : Nat) :
    (∃ other, r.otherPrefix sample n = some other ∧ r.arrange other ∧ sample.take n ≠ other.take n) ↔
      r.uniquePrefix n = false := by
  rw [← otherPrefix_isSome_iff valid, Option.isSome_iff_exists]
  exact ⟨fun ⟨other, found, _⟩ => ⟨other, found⟩,
    fun ⟨other, found⟩ => ⟨other, found, otherPrefix_sound valid found⟩⟩

end Belay.Sqlite.Model.Bags.Ranked
