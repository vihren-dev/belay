module

public import Belay.Sqlite.Model.Bags.PrefixWitnesses
public import Belay.Core.Symbolic
import Belay.Sqlite.Model.Bags.PairPrefixLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.ProjectedLaws
import Belay.Sqlite.Model.Bags.WindowMappingLaws
import all Belay.Sqlite.Model.Bags.PrefixWitnesses

public section

set_option doc.verso true

/-! Prove the size, distinctness and representation laws for prefix
examples so they can replace enumeration of all arrangements. -/

namespace Belay.Sqlite.Model.Bags.Ranked
open Belay.Core.Symbolic
variable {α S : Type} [DecidableEq α] {r : Ranked α} {sample : List α}

/-- For every ranking, sample, limit and requested reply, the list
contains at most three examples, even for an invalid sample.
Proof sketch: inspect each of the three possible list shapes. -/
theorem prefixExamples_length (r : Ranked α) (sample : List α) (n : Nat) (wanted : List α) :
    (r.prefixExamples sample n wanted).length ≤ 3 := by
  simp only [prefixExamples]
  split
  · simp
  · split <;> simp

/-- For every valid full sample, limit and requested reply, all selected
prefixes are distinct. Invalid samples give no guarantee.
Proof sketch: {name}`otherPrefix_sound` separates the first two
entries and explicit checks exclude a repeated third entry. -/
theorem prefixExamples_nodup (valid : r.arrange sample) (n : Nat) (wanted : List α) :
    (r.prefixExamples sample n wanted).Nodup := by
  simp only [prefixExamples]
  split
  · simp
  · rename_i other found
    have ne := (otherPrefix_sound valid found).2
    split
    · rename_i add
      simp only [Bool.and_eq_true, decide_eq_true_eq] at add
      simp [ne, Ne.symm add.1.1.1, Ne.symm add.1.1.2]
    · simp [ne]

/-- For any valid full sample and limit, checking both observed length
and prefix permission accepts exactly the requested replies obtained
by taking the limit from another arrangement. If the limit exceeds the
row count, an otherwise permitted shorter prefix must be rejected.
Proof sketch: use the common arrangement length to determine how many
rows are observable. Extend the requested prefix or split a full
arrangement after those rows. -/
private theorem prefix_iff (valid : r.arrange sample) (n : Nat) (wanted : List α) :
    ((wanted.length == (sample.take n).length) && r.permitsPrefix wanted) = true ↔
      ∃ xs, r.arrange xs ∧ xs.take n = wanted := by
  rw [Bool.and_eq_true, beq_iff_eq, permitsPrefix_iff, List.length_take]
  constructor
  · rintro ⟨len, tail, arranged⟩
    have size := (card_toBag_of_arrange valid).symm.trans (card_toBag_of_arrange arranged)
    rw [size, List.length_append] at len
    refine ⟨_, arranged, ?_⟩
    by_cases h : n ≤ (wanted ++ tail).length
    · rw [List.length_append] at h
      rw [← show wanted.length = n by omega, List.take_left]
    · rw [List.take_of_length_le (by omega)]
      rw [List.length_append] at h
      have empty := List.length_eq_zero_iff.mp (show tail.length = 0 by omega)
      simp [empty]
  · rintro ⟨xs, arranged, rfl⟩
    have size := (card_toBag_of_arrange valid).symm.trans (card_toBag_of_arrange arranged)
    exact ⟨by rw [List.length_take, size], xs.drop n, by rwa [List.take_append_drop]⟩

/-- For every ranking, valid full sample, limit, requested reply and
fixed successor, the selected prefix pairs represent all arrangements
observed at that limit with that successor. The result includes empty
rankings and counts greater than the available rows. It gives no claim
when the sample is invalid or different orders have different successors.

Representation pairs all prefixes at {lit}`n` with {lit}`s` for
the specific requested reply {lit}`wanted`.
Proof sketch: when {name}`otherPrefix` fails, every observable prefix
equals the sample prefix. Otherwise both selected witnesses are genuine
and prove diversity. The requested reply is already present or passes
the length and permission tests of {name}`prefix_iff` exactly when
some arrangement produces it. -/
theorem prefixExamples_representatives (valid : r.arrange sample) (n : Nat) (wanted : List α) (s : S) :
    Representatives wanted (fun z => z ∈ (r.prefixExamples sample n wanted).map fun ys => (ys, s))
      ((fun xs => (xs.take n, s)) <$> r.arrange) := by
  simp only [prefixExamples]
  cases found : r.otherPrefix sample n with
  | none =>
    have fixed := (uniquePrefix_iff ..).mp ((otherPrefix_none_iff valid n).mp found)
    constructor
    · intro z mem
      exact ⟨sample, valid, List.mem_singleton.mp mem⟩
    · rintro t ⟨xs, ok, pair⟩
      rw [pair]
      dsimp only
      rw [fixed xs sample ok valid]
      exact List.mem_cons_self
    · rintro y ⟨t, xs, ok, pair⟩
      refine .inl ⟨t, ?_⟩
      rw [pair]
      dsimp only
      rw [fixed xs sample ok valid]
      exact List.mem_cons_self
  | some other =>
    obtain ⟨second, ne⟩ := otherPrefix_sound valid found
    have check := prefix_iff valid n wanted
    simp only [Bool.and_eq_true] at check
    simp only [Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro z mem
      split at mem
      · rename_i add
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact ⟨sample, valid, rfl⟩
        · exact ⟨other, second, rfl⟩
        · obtain ⟨ys, ok, eq⟩ := check.mp add.2.2
          exact ⟨ys, ok, congrArg (fun z => (z, s)) eq.symm⟩
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact ⟨sample, valid, rfl⟩
        · exact ⟨other, second, rfl⟩
    · rintro t ⟨xs, ok, pair⟩
      obtain ⟨reply, state⟩ := Prod.mk.inj pair
      subst t
      have possible := check.mpr ⟨xs, ok, reply.symm⟩
      split
      · simp
      · rename_i no
        by_cases hit : wanted = sample.take n
        · simp [hit]
        by_cases hit₂ : wanted = other.take n
        · simp [hit₂]
        exact False.elim (no ⟨hit, hit₂, possible⟩)
    · intro _ _
      right
      refine ⟨sample.take n, other.take n, ⟨s, ?_⟩, ⟨s, ?_⟩, ne⟩ <;> split <;> simp

/-- For every ranking, projection, valid sample, limit, requested projected reply
and fixed successor, selecting examples on the projected ranking
represents all original arrangements after projection and truncation.
The projection may identify distinct inputs. The result pairs each
projected prefix with {lit}`s` for {lit}`wanted`. It makes no claim for
invalid samples or order-dependent successors.
Proof sketch: {name}`arrange_map` transports the sample and the entire
set of outputs. Apply {name}`prefixExamples_representatives` there. -/
theorem prefixExamples_map_representatives {β : Type} {rank : Ranked β} {xs : List β}
    (f : β → α) (valid : rank.arrange xs) (n : Nat) (wanted : List α) (s : S) :
    Representatives wanted
      (fun z => z ∈ ((rank.map f).prefixExamples (xs.map f) n wanted).map fun ys => (ys, s))
      ((fun ys => ((ys.map f).take n, s)) <$> rank.arrange) := by
  have mapped : (rank.map f).arrange (xs.map f) := by
    rw [arrange_map]
    exact ⟨xs, valid, rfl⟩
  have result := prefixExamples_representatives mapped n wanted s
  rw [arrange_map, Functor.map_map] at result
  exact result

end Belay.Sqlite.Model.Bags.Ranked
