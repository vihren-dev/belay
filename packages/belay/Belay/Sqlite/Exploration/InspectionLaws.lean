module

public import Belay.Sqlite.Exploration.Inspection
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.Inspection

public section

set_option doc.verso true

/-! Prove the public inspection verdicts against all possible histories
under the supplied initial assumptions. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model Belay.Core.Symbolic

/-- State that the represented systems are possible for every
completion and the hidden slots are well formed. Require the converse
only while the history remains complete. This predicate needs no
membership witnesses from empty sets. -/
def State.Valid {E : Type} (s : State) (original : E → ND SqliteSystem) : Prop :=
  s.frontier.Valid original

/-- Every {name}`start` establishes {name}`State.Valid` for exactly the
supplied private database at every completion. Proof sketch: specialize
{name}`RowFrontier.valid_start` to one system. -/
theorem valid_start {E : Type} (db : Database) :
    (start db).Valid (fun _ : E => fun s => s = initialSystem db) := by
  have v := RowFrontier.valid_start (E := E) [initialSystem db]
  simp only [List.mem_singleton] at v
  exact v

/-- For every successful {name}`startAlternatives`, the result satisfies
{name}`State.Valid` relative to membership in the supplied systems at
every completion. A failed initialization makes no claim.
Proof sketch: only successful validation returns an initial frontier. -/
theorem valid_startAlternatives {E : Type} {systems : List SqliteSystem} {state : State}
    (ok : startAlternatives systems = .ok state) :
    state.Valid (fun _ : E => fun s => s ∈ systems) := by
  unfold startAlternatives at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      exact RowFrontier.valid_start systems

/-- Relate verdicts to a recorded answer and the possible answers
for each completion.

* {name}`Conformance.permitted` requires the recorded answer in every completion.
* {name}`Conformance.forbidden` excludes it in every completion.
* {name}`Uniqueness.unique` requires a single witness that is the sole
  possible answer in every completion.
* {name}`Uniqueness.multiple` requires two distinct possible answers
  within each completion. They can differ between completions.

{name}`Conformance.undecided` and {name}`Uniqueness.undecided` impose
no condition on their respective axes. With no completions all universal
conditions are vacuous. The unique case still needs an answer witness,
which the recorded answer can supply. -/
def CheckResult.Correct {E α : Type} (r : CheckResult) (wanted : α)
    (possible : E → ND α) : Prop :=
  (r.conformance = .permitted → ∀ i, possible i wanted) ∧
  (r.conformance = .forbidden → ∀ i, ¬ possible i wanted) ∧
  (r.uniqueness = .unique → ∃ a, ∀ i x, possible i x ↔ x = a) ∧
  (r.uniqueness = .multiple → ∀ i, ∃ a b, possible i a ∧ possible i b ∧ a ≠ b)

/-- Assume an inhabited completion type, a {name}`State.Valid` input and
agreement of every known inspection with exactly the original readings.
For every successful {name}`State.checkInspection`, handle, projection,
requested answer, operation ID and retention limit,

* {name}`CheckResult.Correct` holds for the replies before filtering.
* {name}`State.Valid` holds for all original states giving the requested
  answer, with reverse inclusion required only with successor coverage.

Unknown fields do not constrain the supplied possibilities. A failed
invocation makes no claim. Proof sketch: apply the inspection theorem,
then use the four evidence laws and the input slot invariant. -/
theorem State.checkInspection_correct {E α : Type} [DecidableEq α]
    {s : State} {original : E → ND SqliteSystem} (inputs : Nonempty E)
    (h : s.Valid original) {handle : Int} {read : RowFrontier.Inspection α}
    {wanted : α} {operation limit : Option Nat} {r : CheckResult}
    (ok : s.checkInspection handle read wanted operation limit = .ok r)
    (possible : E → SqliteSystem → ND α)
    (known : ∀ i t a, read (t.inspect handle) = some a → ∀ b, possible i t b ↔ b = a) :
    r.Correct wanted (fun i => original i >>= fun t =>
      History.replies (RowFrontier.inspectStep possible i t)) ∧
    r.next.Valid (fun i => original i >>= fun t =>
      History.matching (RowFrontier.inspectStep possible i t) wanted) := by
  obtain ⟨e, next⟩ := RowFrontier.inspect_history inputs h.1 h.2 handle read wanted limit possible known
  unfold checkInspection at ok
  cases eq : s.reserve operation with
  | error err => simp [eq] at ok
  | ok pair =>
    rcases pair with ⟨scope, roots⟩
    simp only [eq] at ok
    cases ok
    exact ⟨⟨e.permitted, e.forbidden, e.unique, e.multiple⟩,
      next, fun c mem => h.2 c (s.frontier.inspect_subset handle read wanted limit mem)⟩

end Belay.Sqlite.Exploration
