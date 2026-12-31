import BelayFoundations.Observation

set_option doc.verso true

/-! Test the closure premise for transfer from prefixes to whole executions. -/

namespace FoundationTests.Progress
open BelayFoundations.Obs BelayFoundations.Completion
namespace Stream
/--
For every time there is a tick at or after that time whose value is true.
For example, the constant true stream is productive. Use the predicate that
admits all streams when events need no recurrence guarantee.
-/
def Productive (t : Nat → Bool) := ∀ n, ∃ i, n ≤ i ∧ t i = true

/--
The predicate that admits every Boolean stream and the predicate that
admits just productive streams satisfy exactly the same prefix tests.
Extend any unrestricted prefix by true at every position after its depth
to get a productive witness. A productive witness already qualifies as
an unrestricted witness.
-/
theorem same_prefixes : Same prefixes (fun _ : Nat → Bool => True) Productive := by
  apply (same_iff _ _ _).mpr
  constructor
  · rintro ⟨n,t⟩ ⟨s,_,e⟩
    refine ⟨fun i => if i ≤ n then s i else true, ?_, ?_⟩
    · intro k
      exact ⟨n+k+1,by omega,by simp [show ¬ n+k+1 ≤ n by omega]⟩
    · intro i hi
      simpa [hi] using e i hi
  · rintro _ ⟨s,_,e⟩
    exact ⟨s,trivial,e⟩

/--
It is false that every admitted unrestricted stream is productive. The
constant false stream is an admitted counterexample.
-/
theorem loss : ¬ (∀ t, True → Productive t) := by
  intro h
  obtain ⟨_,_,bad⟩ := h (fun _ => false) trivial 0
  contradiction

/--
Productivity of a Boolean stream is not a closed property. If it were
closed, {name}`same_prefixes` and {name}`complete_of_closed` would imply
that every unrestricted stream is productive, contradicting {name}`loss`.
-/
theorem open_obligation : ¬ Closed Productive := fun h =>
  loss (complete_of_closed h ((same_iff _ _ _).mp same_prefixes).1)
end Stream

end FoundationTests.Progress
