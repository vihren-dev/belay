module

public import Belay.Sqlite.Model.Query.Eval.StepDelivery
import all Belay.Sqlite.Model.Query.Eval.StepDelivery

public section

set_option doc.verso true

/-! Stream delivery as a sequence of projection steps. The host bound
counts emitted rows independently of the size of the skipped prefix. -/

namespace Belay.Sqlite.Model.Resolved.StepProjection
variable (p : StepProjection) (source : StepClock.Source) (s : StepClock Value)
  (rows : List (List Value)) (limit : Option Nat)

/-- The streaming loop of {name}`deliver` after the initial zero-limit
test, with an arbitrary accumulator. This proof helper lets us shift
a delivered prefix out of the loop. It is not a new execution path. -/
private def collected (output : Array (List Value)) : Output := Id.run do
  let mut clock := s
  let mut result := output
  for cells in rows do
    let some ctx := p.context cells | continue
    match p.project source ctx cells clock with
    | .error reason => return ⟨result.toList, .failed reason⟩
    | .ok (row, next) =>
      result := result.push row
      clock := next.advance
      if limit == some result.size then return ⟨result.toList, .stopped clock⟩
  if let some n := limit then
    if n ≤ result.size then return ⟨result.toList.take n, .stopped clock⟩
  return ⟨result.toList, .finished clock⟩

/-- For every input and limit, streaming either stops immediately on a
zero bound or starts with an empty accumulator. Proof sketch: reduce
the streaming branches of {name}`deliver` by definition. -/
private theorem deliver_eq :
    p.deliver source .stream s rows limit =
      if limit = some 0 then ⟨[], .stopped s⟩ else collected p source s rows limit #[] := by
  simp only [deliver, collected, beq_iff_eq]
  split <;> rfl

/-- Skipping any filtered head preserves the accumulator and the step.
Proof sketch: unfold the first loop iteration. -/
private theorem skip (out : Array (List Value)) (cells : List Value) (h : p.context cells = none) :
    collected p source s (cells :: rows) limit out = collected p source s rows limit out := by
  simp only [collected, List.forIn_cons, h, pure_bind]

/-- If projecting the visible head fails, preserve every accumulated row
and the exact reason. Proof sketch: the first iteration exits the loop. -/
private theorem fail (out : Array (List Value)) {cells ctx reason} (h : p.context cells = some ctx)
    (e : p.project source ctx cells s = .error reason) :
    collected p source s (cells :: rows) limit out = ⟨out.toList, .failed reason⟩ := by
  simp only [collected, List.forIn_cons, h, e, pure_bind]
  rfl

/-- If projecting the visible head succeeds, append its row and advance
the clock. Stop exactly when this reaches the limit. Proof sketch:
reduce the iteration and use the size after pushing one element. -/
private theorem push (out : Array (List Value)) {cells ctx row next} (h : p.context cells = some ctx)
    (e : p.project source ctx cells s = .ok (row, next)) :
    collected p source s (cells :: rows) limit out =
      if limit = some (out.size + 1) then ⟨(out.push row).toList, .stopped next.advance⟩
      else collected p source next.advance rows limit (out.push row) := by
  simp only [collected, List.forIn_cons, h, e, Array.size_push, beq_iff_eq]
  split <;> rfl

/-- For any accumulator, placing one extra row in front and increasing
any finite bound by one prepends exactly that row to the output without
changing the final status. This includes a fault after the prefix.
Proof sketch: induct over the remaining input. The two accumulator sizes
differ by one, so the same projected occurrence reaches the bound.
On exhaustion the shifted take includes the additional head. -/
private theorem shift (r : List Value) (acc more : Array (List Value))
    (prefixEq : more.toList = r :: acc.toList) :
    collected p source s rows (limit.map Nat.succ) more =
      let tail := collected p source s rows limit acc
      ⟨r :: tail.rows, tail.status⟩ := by
  induction rows generalizing s acc more with
  | nil =>
    have size : more.size = acc.size + 1 := by simpa using congrArg List.length prefixEq
    cases limit with
    | none => simp [collected, prefixEq]
    | some n => simp [collected, prefixEq, size]; split <;> rfl
  | cons cells rows ih =>
    cases h : p.context cells with
    | none => rw [skip p source s rows _ _ _ h, skip p source s rows _ _ _ h]; exact ih s acc more prefixEq
    | some ctx =>
      cases e : p.project source ctx cells s with
      | error => rw [fail p source s rows _ _ h e, fail p source s rows _ _ h e, prefixEq]
      | ok pair =>
        obtain ⟨row,next⟩ := pair
        rw [push p source s rows _ _ h e, push p source s rows _ _ h e]
        have size : more.size = acc.size + 1 := by simpa using congrArg List.length prefixEq
        have test : limit.map Nat.succ = some (more.size + 1) ↔ limit = some (acc.size + 1) := by
          cases limit <;> simp [size]
        simp only [test]
        split
        · simp [prefixEq]
        · exact ih next.advance (acc.push row) (more.push row) (by simp [prefixEq])

/-- For every input, zero allowed rows stops streaming immediately at
the original clock. Proof sketch: the initial test returns directly. -/
theorem stream_zero : p.deliver source .stream s rows (some 0) = ⟨[], .stopped s⟩ := by rfl

/-- For an empty suffix and any nonzero or absent limit the stream
finishes at the original clock. Proof sketch: inspect each limit after
the empty loop. A zero limit instead uses {name}`stream_zero`. -/
theorem stream_nil (live : limit ≠ some 0) :
    p.deliver source .stream s [] limit = ⟨[], .finished s⟩ := by
  rw [deliver_eq, ite_eq_right live]
  cases limit with
  | none => rfl
  | some n => cases n with
    | zero => contradiction
    | succ => rfl

/-- For any limit, a filtered head leaves streaming delivery unchanged.
Proof sketch: outside the zero-limit shortcut apply {name}`skip`. -/
theorem stream_skip {cells} (h : p.context cells = none) :
    p.deliver source .stream s (cells :: rows) limit = p.deliver source .stream s rows limit := by
  rw [deliver_eq, deliver_eq, skip p source s rows limit #[] cells h]

/-- For any nonzero or absent limit, if the first occurrence reaches
projection and fails, streaming returns no rows and the exact failure.
Proof sketch: start the loop empty and use {name}`fail`. -/
theorem stream_fail {cells ctx reason} (h : p.context cells = some ctx)
    (e : p.project source ctx cells s = .error reason) (live : limit ≠ some 0) :
    p.deliver source .stream s (cells :: rows) limit = ⟨[], .failed reason⟩ := by
  rw [deliver_eq, ite_eq_right live, fail p source s rows limit #[] h e]

/-- For any nonzero or absent limit, if the first occurrence projects
a row then streaming prepends that row to delivery of the suffix with
the advanced clock and one fewer permitted row. An absent limit remains
absent. A limit of one stops without inspecting the suffix.
Proof sketch: reduce the first iteration with {name}`push`. If it does
not stop, {name}`shift` transfers the first row out of the accumulator. -/
theorem stream_row {cells ctx row next} (h : p.context cells = some ctx)
    (e : p.project source ctx cells s = .ok (row, next)) (live : limit ≠ some 0) :
    p.deliver source .stream s (cells :: rows) limit =
      let tail := p.deliver source .stream next.advance rows (limit.map Nat.pred)
      ⟨row :: tail.rows, tail.status⟩ := by
  rw [deliver_eq, ite_eq_right live, push p source s rows limit #[] h e, deliver_eq]
  have restore : (limit.map Nat.pred).map Nat.succ = limit := by
    cases limit with
    | none => rfl
    | some n => cases n <;> first | contradiction | rfl
  have law := shift p source next.advance rows (limit.map Nat.pred) row #[] (#[].push row) rfl
  rw [restore] at law
  have test : limit.map Nat.pred = some 0 ↔ limit = some ((#[] : Array (List Value)).size + 1) := by
    cases limit with
    | none => simp
    | some n => cases n <;> first | contradiction | simp
  simp only [test]
  split
  · rfl
  · exact law

end Belay.Sqlite.Model.Resolved.StepProjection
