module

public import Belay.Sqlite.Model.Execution.Dispatch.InspectFrontier
public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionObservationLaws
public import Belay.Sqlite.Model.Execution.Dispatch.RowFrontierLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InspectFrontier
import all Belay.Sqlite.Model.Execution.Dispatch.RowFrontierLaws

public section

set_option doc.verso true

/-! Verify inspection against the full states hidden behind each slot.
A missing field never establishes a negative observation. -/

namespace Belay.Sqlite.Model.RowFrontier

open Belay.Core.Symbolic

variable {α : Type}

/-- For every handle, inspection, candidate, answer and concrete state,
expanding {name}`inspected` yields exactly the represented states whose
own inspection returns that answer. An unavailable field or an empty
slot yields no pair. Proof sketch: inspection agrees with the witness
by {name}`RowCandidate.inspect_eq`. Split on the projected answer. -/
theorem inspected_iff (id : Int) (read : Inspection α) (c : RowCandidate)
    (a : α) (s : SqliteSystem) :
    Selection.expand RowCandidate.representation.γ
      (fun p => p ∈ inspected id read c) (a, s) ↔
      RowCandidate.representation.γ c s ∧ read (s.inspect id) = some a := by
  have eq : Selection.expand RowCandidate.representation.γ
      (fun p => p ∈ inspected id read c) (a, s) ↔
      RowCandidate.representation.γ c s ∧ read (c.system.inspect id) = some a := by
    cases val : read (c.system.inspect id) <;>
      simp [Selection.expand, inspected, val, and_assoc, exists_and_left] <;> try grind
  rw [eq]
  exact and_congr_right fun mem => by rw [RowCandidate.inspect_eq mem]

/-- Inspect every possible original state and leave that state unchanged.
If the field is unavailable, the caller's original semantics may allow
different replies at different completions. -/
def inspectStep {E : Type} (possible : E → SqliteSystem → ND α)
    (i : E) (s : SqliteSystem) : ND (α × SqliteSystem) :=
  fun pair => possible i s pair.1 ∧ pair.2 = s

/-- Assume an inhabited completion type, a valid input history,
well-formed retained slots and agreement of every known reading with
the complete set of answers at every completion. For every handle,
requested reply and retention limit, {name}`inspect` satisfies

* {name}`Evidence.Valid` for replies of {name}`inspectStep` on the
  original states. Reverse inclusion needs incoming coverage, at least
  one slot and a known reading in every slot.
* {name}`History` for the unchanged states that match. Reverse
  inclusion needs incoming coverage, all readings and no overflow.

An unknown field places no restriction on the original reply set.
Empty source sets require no witnesses in their direction of inclusion.
Proof sketch: known fields agree throughout each slot. Apply
{name}`Selection.check_slots` with that single projected pair per slot,
or no pair and a loss of coverage for missing evidence. -/
theorem inspect_history {E : Type} [DecidableEq α] {original : E → ND SqliteSystem}
    {front : RowFrontier} (inputs : Nonempty E)
    (h : History original front.denote front.complete)
    (wf : ∀ c ∈ front.slots, LayoutAssignment.WellFormed c.components c.system)
    (id : Int) (read : Inspection α) (wanted : α) (limit : Option Nat)
    (possible : E → SqliteSystem → ND α)
    (known : ∀ i s a, read (s.inspect id) = some a → ∀ b, possible i s b ↔ b = a) :
    let result := front.inspect id read wanted limit
    result.evidence.Valid wanted result.coverage
      (fun i => original i >>= fun s => History.replies (inspectStep possible i s)) ∧
    History (fun i => original i >>= fun s => History.matching (inspectStep possible i s) wanted)
      result.next.denote result.next.complete := by
  let search := inspected id read
  let runs := fun c => (fun p => p ∈ search c : ND (α × RowCandidate))
  let full := (front.slots.map search).all fun xs => !xs.isEmpty
  have recover (ok : full = true) (c : RowCandidate) (mem : c ∈ front.slots)
      (s : SqliteSystem) (rep : RowCandidate.representation.γ c s)
      (i : E) (a : α) (ha : possible i s a) : read (s.inspect id) = some a := by
    have found := List.all_eq_true.mp ok _ (List.mem_map_of_mem mem)
    cases eq : read (s.inspect id) with
    | none =>
      rw [RowCandidate.inspect_eq rep] at eq
      simp [search, inspected, eq] at found
    | some b => exact congrArg some ((known i s b eq a).mp ha).symm
  have result := Selection.check_slots (decode := RowCandidate.representation.γ) inputs h (inspectStep possible) search runs
    wanted limit ⟨full, full⟩ (fun _ _ => Representatives.refl _ _)
  have live : ∀ c ∈ front.slots, ∀ a d, runs c (a, d) → ∃ s, RowCandidate.representation.γ d s := by
    intro c mem a d hit
    cases val : read (c.system.inspect id) <;> simp [runs, search, inspected, val] at hit
    rw [← hit.2]
    exact ⟨_, c.witness_mem (wf c mem)⟩
  have replies (c : RowCandidate) (mem : c ∈ front.slots) :
      History (fun i => RowCandidate.representation.γ c >>=
        fun s => History.replies (inspectStep possible i s))
        (History.replies (Selection.expand RowCandidate.representation.γ (runs c))) full := by
    constructor
    · rintro i a ⟨s, hit⟩
      obtain ⟨rep, obs⟩ := (inspected_iff id read c a s).mp hit
      exact ⟨s, rep, s, (known i s a obs a).mpr rfl, rfl⟩
    · rintro ok i a ⟨s, rep, t, ha, _⟩
      exact ⟨s, (inspected_iff id read c a s).mpr ⟨rep, recover ok c mem s rep i a ha⟩⟩
  have states (c : RowCandidate) (mem : c ∈ front.slots) :
      History (fun i => RowCandidate.representation.γ c >>=
        fun s => History.matching (inspectStep possible i s) wanted)
        (History.matching (Selection.expand RowCandidate.representation.γ (runs c)) wanted) full := by
    constructor
    · intro i s hit
      obtain ⟨rep, obs⟩ := (inspected_iff id read c wanted s).mp hit
      exact ⟨s, rep, (known i s wanted obs wanted).mpr rfl, rfl⟩
    · rintro ok i t ⟨s, rep, ha, eq⟩
      change t = s at eq
      subst t
      exact (inspected_iff id read c wanted s).mpr ⟨rep, recover ok c mem s rep i wanted ha⟩
  obtain ⟨e, next⟩ := result live replies states
  obtain ⟨seen, summary, sound, complete⟩ := e.justified
  simp only [inspect, ← List.flatMap_def]
  exact ⟨⟨inputs, seen, summary, sound, fun ok => complete (Bool.and_eq_true_iff.mp ok).2⟩, next⟩

end Belay.Sqlite.Model.RowFrontier
