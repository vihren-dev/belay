module

public import Belay.Sqlite.Model.Values.Core.Counters
import all Belay.Sqlite.Model.Values.Core.Counters

public section

set_option doc.verso true

/-! Laws for connection counter reads and updates. -/

namespace Belay.Sqlite.Model

/-- For every counters, applying the counts of a statement that leaves the counters gives the
same counters. Proof sketch: the definitions. -/
@[simp] theorem Counters.apply_default (counters : Counters) : counters.apply {} = counters := by
  simp [Counters.apply, Option.or]

/-- For every counters, the view for a statement that reads no counter knows none of them. Proof
sketch: no kind is in the empty list, so each field is none. -/
@[simp] theorem Counters.view_nil (counters : Counters) : counters.view [] = {} := by
  simp [Counters.view]

/-- For every counters, no counter is unknown for a statement that reads none. Proof sketch: the
empty list has no first element. -/
@[simp] theorem Counters.firstUnknown_nil (counters : Counters) : counters.firstUnknown [] = none := by
  rfl

/-- For every counters and list of kinds, if the first counters know every kind of the list, each
of those kinds has a value in the first counters. Proof sketch: a kind without a value would be
found by {name}`Counters.firstUnknown`. -/
theorem Counters.read_ne_none_of_firstUnknown {counters : Counters} {reads : List CounterKind}
    (known : counters.firstUnknown reads = none) {kind : CounterKind} (member : kind ∈ reads) :
    counters.read kind ≠ none := by
  intro absent
  have := List.find?_eq_none.mp known kind member
  simp [absent] at this

/-- For every pair of counters where the first know at most what the second know, and every kind
that the first counters know, the second counters have the same value for the kind. Proof sketch:
split on the kind; the known value of the first rules out the case that it is unknown. -/
theorem Counters.LessKnown.read_eq {first second : Counters} (less : first.LessKnown second)
    {kind : CounterKind} (known : first.read kind ≠ none) : second.read kind = first.read kind := by
  obtain ⟨changes, total, last⟩ := less
  cases kind <;> simp only [Counters.read] at known ⊢
  · rcases changes with unknown | same
    · simp [unknown] at known
    · rw [same]
  · rcases total with unknown | same
    · simp [unknown] at known
    · rw [same]
  · rcases last with unknown | same
    · exact absurd unknown known
    · exact same.symm

/-- For every pair of counters where the first know at most what the second know, and every list
of kinds that the first counters know: the views for the list ({name}`Counters.view`) are the
same, and the second counters know the list too. Proof sketch: a kind of the list has a value in
the first counters, so the second counters have the same value ({name}`Counters.LessKnown.read_eq`);
a kind outside the list is unknown in both views. -/
theorem Counters.LessKnown.view_eq {first second : Counters} (less : first.LessKnown second)
    {reads : List CounterKind} (known : first.firstUnknown reads = none) :
    first.view reads = second.view reads ∧ second.firstUnknown reads = none := by
  have same : ∀ kind ∈ reads, second.read kind = first.read kind := fun kind member =>
    less.read_eq (Counters.read_ne_none_of_firstUnknown known member)
  refine ⟨?_, ?_⟩
  · have changes : CounterKind.changes ∈ reads → first.changes = second.changes := fun member => by
      have := same _ member
      exact Option.map_injective (fun _ _ => Int.ofNat.inj) this.symm
    have total : CounterKind.totalChanges ∈ reads → first.totalChanges = second.totalChanges := fun member => by
      have := same _ member
      exact Option.map_injective (fun _ _ => Int.ofNat.inj) this.symm
    have last : CounterKind.lastInsertRowid ∈ reads → first.lastInsertRowid = second.lastInsertRowid := fun member => by
      have := same _ member
      exact this.symm
    simp only [Counters.view, Counters.mk.injEq, List.contains_iff_mem]
    exact ⟨by by_cases member : CounterKind.changes ∈ reads <;> simp [member, changes],
      by by_cases member : CounterKind.totalChanges ∈ reads <;> simp [member, total],
      by by_cases member : CounterKind.lastInsertRowid ∈ reads <;> simp [member, last]⟩
  · apply List.find?_eq_none.mpr
    intro kind member unknown
    have := same kind member
    have firstKnown := Counters.read_ne_none_of_firstUnknown known member
    simp only [decide_eq_true_eq] at unknown
    rw [unknown] at this
    exact firstKnown this.symm

/-- For every pair of counters where the first know at most what the second know, and every
counts: the first counters after the counts know at most what the second counters after the counts
know. Proof sketch: a value that the counts set is the same on both sides; otherwise the value of
the first counters is unknown or the same as the second, and the total adds the same number. -/
theorem Counters.LessKnown.apply {first second : Counters} (less : first.LessKnown second) (counts : Counts) :
    (first.apply counts).LessKnown (second.apply counts) := by
  obtain ⟨changes, total, last⟩ := less
  refine ⟨?_, ?_, ?_⟩
  · rcases h : counts.changes with _ | value
    · simpa [Counters.apply, h] using changes
    · simp [Counters.apply, h]
  · rcases total with h | h <;> simp [Counters.apply, h]
  · rcases h : counts.lastRowid with _ | value
    · simpa [Counters.apply, h] using last
    · simp [Counters.apply, h]

/-- A known change count is sufficient for a singleton changes read.
Proof sketch: compute the one lookup and substitute its result. -/
theorem Counters.firstUnknown_changes {c : Counters} {n : Nat} (known : c.changes = some n) :
    c.firstUnknown [.changes] = none := by simp [Counters.firstUnknown, Counters.read, known]

end Belay.Sqlite.Model
