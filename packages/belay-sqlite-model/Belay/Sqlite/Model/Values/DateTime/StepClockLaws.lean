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


/-- For every step clock there is a request scope in which allocation
with tag zero and site zero yields the path of {name}`question`.
Proof sketch: project the
allocated path from the clock question. -/
theorem question_site {α : Type} (s : StepClock α) :
    ∃ root : Belay.Core.Effects.RequestScope, s.question.id.path = (root.allocate 0 0).1 :=
  ⟨s.root, rfl⟩


/-- For any step and site, advancing the native step retains the same
cached value or absence. Proof sketch: the root advances and the current
reading clears, while the stored site list remains unchanged. -/
theorem lookup_advance {α : Type} (s : StepClock α) (site : List Nat) :
    s.advance.lookup site = s.lookup site := by rfl

variable {β : Type} {a b : Source}
/-- For each starting clock, a present first reading at {name}`question`
differing from the second lookup imposes no condition. Otherwise, success
requires the same value and clock in both runs and an unchanged question.
Failure identifies that question and requires an absent first reading.
Then the second run is unconstrained if its reading is present and must
fail with the same identifier if its reading is absent. -/
@[expose] def LocalRead (a b : Source)
    (x y : StepClock α → Except RequestId (β × StepClock α)) : Prop :=
  ∀ s, (a s.question = none ∨ a s.question = b s.question) →
    match x s with
    | .ok (v, t) => y s = .ok (v, t) ∧ t.question = s.question
    | .error i => i = s.question.id ∧ a s.question = none ∧
        (b s.question = none → y s = .error i)

/-- Every value computed solely from the current reading satisfies
{name}`LocalRead`. Proof sketch: a cached reading fixes the answer.
Otherwise compare the two source lookups. -/
theorem local_demand (a b : Source) (f : Int → β) :
    LocalRead a b (fun s : StepClock α => do
      let (ms, t) ← s.demand a
      return (f ms, t)) (fun s => do
      let (ms, t) ← s.demand b
      return (f ms, t)) := by
  intro s agree
  cases current : s.current with
  | some => simp only [demand, current, bind, Except.bind]; exact ⟨rfl, rfl⟩
  | none =>
    cases ha : a s.question with
    | none =>
      simp only [demand, current, ha, bind, Except.bind]
      exact ⟨trivial, trivial, fun missing => by rw [missing]⟩
    | some v =>
      have hb := (agree.resolve_left (by simp [ha])).symm.trans ha
      simp only [demand, current, ha, hb, bind, Except.bind]
      exact ⟨rfl, rfl⟩

/-- For every pair of sources, date function and argument list, evaluating
{name}`date` with each source satisfies {name}`LocalRead`.
Proof sketch: time-independent calls are constant. The others use
{name}`local_demand`. -/
theorem local_date (a b : Source) (f : Resolved.DateFunction) (args : List Value) :
    LocalRead a b (fun s : StepClock Value => s.date a f args)
      (fun s => s.date b f args) := by
  by_cases reads : f.demands args = true
  · have eq (z : Source) : (fun s : StepClock Value => s.date z f args) =
        (fun s => do
          let (ms, t) ← s.demand z
          return (f.value ms args, t)) := by
      funext s
      simp only [date, reads, ↓reduceIte]
      cases s.demand z <;> rfl
    rw [eq a, eq b]
    exact local_demand a b (fun ms => f.value ms args)
  · simp only [date, reads]
    exact fun _ _ => ⟨rfl, rfl⟩

/-- A once cache preserves {name}`LocalRead` for every site. Proof sketch:
a hit reads no input and saving a new value keeps the question unchanged. -/
theorem LocalRead.once {x y : StepClock α → Except RequestId (α × StepClock α)}
    (ok : LocalRead a b x y) (site : List Nat) :
    LocalRead a b (fun s => s.once site x) (fun s => s.once site y) := by
  intro s agree
  have h := ok s agree
  cases cache : s.saved.lookup site <;> simp only [StepClock.once, cache]
  case some => exact ⟨trivial, trivial⟩
  case none =>
    cases eq : x s with
    | error i =>
      rw [eq] at h
      exact ⟨h.1, h.2.1, fun missing => by rw [h.2.2 missing]⟩
    | ok pair =>
      rcases pair with ⟨v,t⟩
      rw [eq] at h
      rw [h.1]
      exact ⟨rfl, h.2⟩

end StepClock
end Belay.Sqlite.Model
