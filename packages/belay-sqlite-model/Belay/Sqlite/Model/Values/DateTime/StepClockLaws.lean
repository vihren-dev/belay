module

public import Belay.Sqlite.Model.Values.DateTime.StepClock
import all Belay.Sqlite.Model.Values.DateTime.StepClock
import Belay.Sqlite.Model.Values.DateTime.DemandLaws
import Belay.Core.Effects

public section

set_option doc.verso true

/-! A native step shares its reading. Subsequent steps share only cached
expression values. A missing reading stops a new demand. -/

namespace Belay.Sqlite.Model
open Belay.Core.Effects
namespace StepClock
variable {α : Type}

/-- Every step advances the native index by one, even after no demands.
Proof sketch: only the step occurrence counter changes. -/
theorem index_advance (s : StepClock α) : s.advance.index = s.index + 1 := by
  simp [index, advance, RequestScope.occurrence_allocate]

/-- The allocated question always asks for the VFS clock. -/
theorem question_kind (s : StepClock α) : s.question.kind = SqliteRequest.clock := by rfl

/-- Two steps ask the same question exactly when they have the same
invocation path and call number. Proof sketch: each path has a fixed
request site and an occurrence for the native step. -/
theorem question_eq_iff (s t : StepClock α) :
    s.question.id = t.question.id ↔ s.index = t.index ∧ s.invocation = t.invocation := by
  simp [index, invocation, question, RequestScope.allocate_eq_iff]

/-- Every successful demand returns a permitted time. Proof sketch:
both the source and the saved value carry the domain proof. -/
theorem demand_permitted {s t : StepClock α} {source : Source} {x : Int}
    (ok : s.demand source = .ok (x, t)) : SqliteRequest.clock.permits x := by
  unfold demand at ok
  split at ok
  · rename_i time _
    cases ok
    exact time.property
  · split at ok
    · contradiction
    · rename_i time _
      cases ok
      exact time.property

/-- After a successful demand the same step returns the same time with
any source. Proof sketch: a hit preserves the cache and a miss fills it. -/
theorem demand_again {s t : StepClock α} {source : Source} {x : Int}
    (ok : s.demand source = .ok (x, t)) (other : Source) : t.demand other = .ok (x, t) := by
  unfold demand at ok
  split at ok
  · rename_i h
    cases ok
    simp [demand, h]
  · split at ok
    · contradiction
    · cases ok
      rfl

/-- A missing reading in a fresh step gives a gap for that step even
if the previous step had a reading. -/
theorem missing (s : StepClock α) (source : Source)
    (absent : source s.advance.question = none) :
    s.advance.demand source = .error s.advance.question.id := by
  unfold demand
  rw [show s.advance.current = none from rfl]
  simp [absent]

/-- If {name}`once` returns a value and state t, applying {name}`once`
at the same site immediately after advancing t returns that value and leaves
the advanced state unchanged for every replacement evaluator. A failed
first call implies nothing. Proof sketch: either the entry existed
or the successful evaluation inserted it. Advancing keeps both. -/
theorem once_advance {s t : StepClock α} {site : List Nat} {evaluate} {x : α}
    (ok : s.once site evaluate = .ok (x, t)) (other) :
    t.advance.once site other = .ok (x, t.advance) := by
  unfold once at ok
  split at ok
  · rename_i h
    cases ok
    simp [once, advance, h]
  · split at ok
    · contradiction
    · cases ok
      simp [once, advance]

/-- A call without a demand returns the same value as ordinary evaluation
at any clock, even without an external reading. It leaves the step untouched.
Proof sketch: use the date function's independence from the clock. -/
theorem date_free (s : StepClock α) (source : Source) (f : Resolved.DateFunction)
    (args : List Value) (h : f.demands args = false) (ms : Int) :
    s.date source f args = .ok (f.value ms args, s) := by
  simp [date, h, f.value_fixed args h 0 ms]

/-- At every step with an available reading, each date call returns
the ordinary evaluator's value at that reading. Proof sketch: split
on demand and use clock independence for the skipped case. -/
theorem date_value {s t : StepClock α} {source : Source} {ms : Int}
    (ok : s.demand source = .ok (ms, t)) (f : Resolved.DateFunction) (args : List Value) :
    (s.date source f args).map Prod.fst = .ok (f.value ms args) := by
  cases h : f.demands args with
  | false => rw [date_free s source f args h ms]; rfl
  | true => simp [date, h, ok, Except.map]

end StepClock
end Belay.Sqlite.Model
