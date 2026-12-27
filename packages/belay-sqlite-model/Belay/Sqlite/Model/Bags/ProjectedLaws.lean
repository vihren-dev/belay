module

public import Belay.Sqlite.Model.Bags.PrefixLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Core.Nondeterminism

public section

set_option doc.verso true

/-! Prove permission and uniqueness equivalences for projected
rankings because distinct input rows may have
the same image, including within a single tie group. -/

namespace Belay.Sqlite.Model.Bags.Ranked

variable {α β : Type} [DecidableEq β]

/-- For every projection, rank and observation, the mapped ranking
permits the entire observation exactly when some original arrangement
projects to it. No injectivity is required. Proof sketch: combine
{name}`permits_iff` and {name}`arrange_map`. -/
theorem permits_map_iff (f : α → β) (r : Ranked α) (rows : List β) :
    (r.map f).permits rows = true ↔ ∃ xs, r.arrange xs ∧ xs.map f = rows := by
  rw [permits_iff, arrange_map, ND.map_apply]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- For any projection, rank, requested length and observation, the
length check and {name}`permitsPrefix` on the mapped rank both pass
exactly when an original arrangement has at least that many rows
and its projected prefix is the observation. Early exhaustion cannot
witness this request. A request for zero rows accepts the empty list.
Proof sketch: extend the observation to a mapped arrangement and lift
it with {name}`arrange_map`. Conversely append the projected suffix. -/
theorem permitsPrefix_map_iff (f : α → β) (r : Ranked α) (n : Nat) (rows : List β) :
    (rows.length == n && (r.map f).permitsPrefix rows) = true ↔
      ∃ xs, r.arrange xs ∧ n ≤ xs.length ∧ (xs.map f).take n = rows := by
  rw [Bool.and_eq_true, beq_iff_eq, permitsPrefix_iff, arrange_map]
  simp only [ND.map_apply]
  constructor
  · rintro ⟨len, tail, xs, arranged, whole⟩
    have size := congrArg List.length whole
    rw [List.length_map, List.length_append, len] at size
    exact ⟨xs, arranged, by omega, by rw [← whole, ← len, List.take_left]⟩
  · rintro ⟨xs, arranged, enough, rfl⟩
    exact ⟨by simp [Nat.min_eq_left enough], (xs.map f).drop n, xs, arranged,
      List.take_append_drop ..⟩

/-- For any projection and ranking, the mapped rank has one full
output exactly when every pair of original arrangements projects to
equal lists. For example, a constant projection hides every tie.
Proof sketch: the ranking has an arrangement, and {name}`arrange_map`
describes all mapped outputs, including collisions. -/
theorem uniqueRows_map_iff (f : α → β) (r : Ranked α) :
    (r.map f).uniqueRows = true ↔
      ∀ xs ys, r.arrange xs → r.arrange ys → xs.map f = ys.map f := by
  rw [uniqueRows_iff, arrange_map, ND.certain_iff]
  simp only [ND.map_apply]
  constructor
  · rintro ⟨_, _, fixed⟩ xs ys x y
    exact (fixed _ ⟨xs, x, rfl⟩).trans (fixed _ ⟨ys, y, rfl⟩).symm
  · intro same
    obtain ⟨xs, x⟩ := r.arrange_nonempty
    refine ⟨xs.map f, ⟨xs, x, rfl⟩, ?_⟩
    rintro _ ⟨ys, y, rfl⟩
    exact same ys xs y x

/-- For every projection, rank and requested length,
{name}`uniquePrefix` on the mapped rank succeeds exactly when
taking that many rows from each projected arrangement gives equal
lists. The comparison includes shorter outputs without a length
guard. Thus an empty ranking gives one possible list even for a
positive request, despite having no prefix of the requested length.
Proof sketch: use {name}`uniquePrefix_iff` and lift both arrangements
through the projection. -/
theorem uniquePrefix_map_iff (f : α → β) (r : Ranked α) (n : Nat) :
    (r.map f).uniquePrefix n = true ↔
      ∀ xs ys, r.arrange xs → r.arrange ys → (xs.map f).take n = (ys.map f).take n := by
  rw [uniquePrefix_iff, arrange_map]
  simp only [ND.map_apply]
  constructor
  · intro same xs ys x y
    exact same _ _ ⟨xs, x, rfl⟩ ⟨ys, y, rfl⟩
  · rintro same _ _ ⟨xs, x, rfl⟩ ⟨ys, y, rfl⟩
    exact same xs ys x y

end Belay.Sqlite.Model.Bags.Ranked
