module

public import Belay.Core.Symbolic.History

public section

set_option doc.verso true

/-! Storage limits apply only after observation. All witnesses retain
the link between the requested value and the returned state. -/

namespace Belay.Core.Symbolic.Selection

variable {A S : Type} {wanted : A} {acc : Selection A S} {runs : ND (A × S)}

/-- Require {name}`Evidence.Describes` at the requested reply for the
projection of all executions. Each retained state follows the requested
reply. When the drop flag is false every such state must be retained.
A true drop flag removes only that last requirement. -/
structure Correct (acc : Selection A S) (wanted : A) (runs : ND (A × S)) : Prop where
  /-- The evidence satisfies {name}`Evidence.Describes` for {name}`wanted`
  and the {name}`History.replies` projection of {name}`runs`. -/
  observed : acc.evidence.Describes wanted (History.replies runs)
  /-- Each retained state occurs with {name}`wanted` in {name}`runs`. -/
  sound : ∀ s ∈ acc.retained, runs (wanted, s)
  /-- When {name}`acc` has a false drop flag, every state paired with
  {name}`wanted` in {name}`runs` must be retained. A true flag requires nothing. -/
  full : acc.dropped = false → ∀ s, runs (wanted, s) → s ∈ acc.retained

/-- For any correct accumulator and additional execution, {name}`push`
is correct for the union with that pair, even at zero capacity.
Proof sketch: update the summary independently, then split on matching
and remaining capacity. Only a matching overflow loses completeness. -/
theorem Correct.push [DecidableEq A] (h : Correct acc wanted runs) (x : A × S) :
    Correct (acc.push wanted x) wanted (fun p => runs p ∨ p = x) := by
  obtain ⟨a, s⟩ := x
  constructor
  · have eq : History.replies (fun p => runs p ∨ p = (a, s)) =
        fun y => History.replies runs y ∨ y = a := by
      funext y
      simp [History.replies, exists_or]
    rw [eq]
    have evidence := Evidence.record_describes h.observed a
    unfold Selection.push
    split <;> first | exact evidence | split <;> exact evidence
  · intro t mem
    by_cases hit : wanted = a
    · subst a
      cases r : acc.remaining with
      | none => simp [Selection.push, r] at mem; exact mem.elim (fun hs => .inr (by rw [hs])) (fun m => .inl (h.sound t m))
      | some n =>
        cases n with
        | zero => exact .inl (h.sound t (by simpa [Selection.push, r] using mem))
        | succ => simp [Selection.push, r] at mem; exact mem.elim (fun hs => .inr (by rw [hs])) (fun m => .inl (h.sound t m))
    · exact .inl (h.sound t (by simpa [Selection.push, hit] using mem))
  · intro kept t run
    by_cases hit : wanted = a
    · subst a
      have all : acc.dropped = false → t = s ∨ t ∈ acc.retained := by
        intro ok
        exact run.elim (fun m => .inr (h.full ok t m)) (fun eq => .inl (congrArg Prod.snd eq))
      cases r : acc.remaining with
      | none => simpa [Selection.push, r] using all (by simpa [Selection.push, r] using kept)
      | some n =>
        cases n with
        | zero => simp [Selection.push, r] at kept
        | succ => simpa [Selection.push, r] using all (by simpa [Selection.push, r] using kept)
    · simp [Selection.push, hit] at kept ⊢
      exact h.full kept t (run.resolve_right (fun eq => hit (congrArg Prod.fst eq)))

/-- For every list of executions, folding from a correct accumulator
describes the union of its runs and the list. Proof sketch: use
{name}`Correct.push` at each head and reassociate the union. -/
theorem Correct.fold [DecidableEq A] (h : Correct acc wanted runs) (xs : List (A × S)) :
    Correct (xs.foldl (Selection.push wanted) acc) wanted (fun p => runs p ∨ p ∈ xs) := by
  induction xs generalizing acc runs with
  | nil => simpa using h
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.mem_cons, or_assoc] using ih (h.push x)

/-- Every result of {name}`collect` is correct for list membership,
including duplicates, the empty input and a zero allowance.
Proof sketch: start from no observations and apply {name}`Correct.fold`. -/
theorem collect_correct [DecidableEq A] (wanted : A) (xs : List (A × S)) (limit : Option Nat) :
    Correct (collect wanted xs limit) wanted (fun p => p ∈ xs) := by
  have empty : Correct ({remaining := limit} : Selection A S) wanted (fun _ => False) :=
    ⟨by
      have eq : History.replies (fun _ : A × S => False) = fun _ => False := by
        funext a
        simp [History.replies]
      rw [eq]
      exact Evidence.empty wanted, by simp, by simp⟩
  simpa [collect] using empty.fold xs

/-- Assume {name}`Correct` for the accumulator, requested value and
execution relation, an inhabited completion type and {name}`History`
for both {name}`History.replies` and {name}`History.matching` with their
respective incoming flags. False flags waive only reverse inclusion.

* The evidence satisfies {name}`Evidence.Valid` for the original replies
  with the observation flag unchanged.
* The retained states satisfy {name}`History` for original matching
  states with {name}`Selection.coverage` applied. A true drop flag
  removes the requirement to retain every matching state.

Proof sketch: correctness gives the exact summary for the original
list. Compose both directions of membership for matching states,
using the reverse direction only when the retained list is complete. -/
theorem Correct.history {E : Type} {possible : E → ND (A × S)} {prior : Coverage}
    (h : Correct acc wanted runs) (inputs : Nonempty E)
    (observations : History (fun i => History.replies (possible i))
      (History.replies runs) prior.observations)
    (successors : History (fun i => History.matching (possible i) wanted)
      (History.matching runs wanted) prior.successors) :
    acc.evidence.Valid wanted (acc.coverage prior) (fun i => History.replies (possible i)) ∧
    History (fun i => History.matching (possible i) wanted)
      (fun s => s ∈ acc.retained) (acc.coverage prior).successors := by
  refine ⟨History.valid (coverage := acc.coverage prior) observations inputs h.observed,
    fun i s mem => successors.sound i s (h.sound s mem), ?_⟩
  intro complete i s run
  simp [coverage] at complete
  exact h.full complete.2 s (successors.full complete.1 i s run)

end Belay.Core.Symbolic.Selection
