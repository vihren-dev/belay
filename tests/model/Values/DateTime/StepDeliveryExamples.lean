import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.Resolved.StepProjection.deliver`
against the step boundaries of a streamed SELECT and a buffered producer.
The proposed readings are keyed by request identity, independently of
the number of expressions evaluated or source rows scanned. -/

namespace StepDeliveryExamples

open Belay.Core.Effects Belay.Sqlite.Model Belay.Sqlite.Model.Resolved

/-- Each execution starts without a clock reading or saved value. -/
private def start : StepClock Value := StepClock.start RequestRoots.empty.automatic.1

/-- Supply UTC seconds zero and two on the corresponding native calls.
A request on step one is missing. -/
private def source : StepClock.Source := fun q => do
  let times := [(start.question.id, 210866760000000),
    (start.advance.advance.question.id, 210866760002000)]
  let ms ← times.lookup q.id
  if h : q.kind.permits ms then some ⟨ms, h⟩ else none

/-- Only the text argument asks for the current time. -/
private def now : List Value := [.text [110,111,119]]

/-- Repeat a row-dependent date expression in two columns. An empty
input record represents a row discarded before projection. -/
private def plan : StepProjection :=
  let e := Expr.date .unixepoch (.cons (.column 0) .nil)
  ⟨[([0], e), ([1], e)], fun row => if row.isEmpty then none else some (.plain 0), fun _ _ => false⟩

/-- Repeat an expected integer in both projections. -/
private def pair (n : Int) : List Value := [.integer n, .integer n]

/-- The middle output makes no demand. The two discarded inputs cost no steps. -/
private def rows : List (List Value) := [[], now, [.integer 2440588], [], now]

#guard (plan.deliver source .stream start rows).rows == [pair 0, pair 43200, pair 2]
#guard (plan.deliver source .buffer start rows).rows == [pair 0, pair 43200, pair 0]
#guard match (plan.deliver source .stream start rows).status with
  | .finished clock => clock.index == 3
  | _ => false
#guard match (plan.deliver source .buffer start rows).status with
  | .finished clock => clock.index == 0
  | _ => false

/-- A saved first projection must leave the other site free to demand time. -/
private def cached : StepProjection := { plan with cached := fun path _ => path == [0] }
#guard (cached.deliver source .stream start rows).rows ==
  [pair 0, [.integer 0, .integer 43200], [.integer 0, .integer 2]]

#guard match plan.deliver source .stream start [now, now] with
  | ⟨prefixRows, .failed (.missing id)⟩ => prefixRows == [pair 0] && id == start.advance.question.id
  | _ => false
#guard match plan.deliver source .stream start [now, now] (some 1) with
  | ⟨prefixRows, .stopped clock⟩ => prefixRows == [pair 0] && clock.index == 1
  | _ => false

/-- A fault before an unresolved clock column must remain the observed
failure. With a buffer the same fault can prevent the first delivery. -/
private def fallible : StepProjection :=
  { plan with columns := ([2], .scalar .abs (.cons (.column 1) .nil)) :: plan.columns }

/-- The second ABS result does not fit in a signed 64-bit integer. -/
private def failingRows := [now ++ [.integer 1], now ++ [.integer (-9223372036854775808)]]

#guard fallible.deliver source .stream start failingRows matches ⟨[[_, _, _]], .failed (.fault .must)⟩
#guard fallible.deliver source .stream start failingRows (some 1) matches ⟨[_], .stopped _⟩
#guard fallible.deliver source .buffer start failingRows (some 1) matches ⟨[], .failed (.fault .must)⟩
#guard fallible.deliver source .buffer start failingRows (some 0) matches ⟨[], .stopped _⟩
#guard plan.deliver source .stream start.advance [] matches ⟨[], .finished _⟩

#guard match plan.deliver source .buffer start rows (some 1) with
  | ⟨out, .stopped clock⟩ => out == [pair 0] && clock.index == 0
  | _ => false
#guard plan.deliver source .buffer start rows (some 3) matches ⟨[_, _, _], .stopped _⟩
#guard plan.deliver source .buffer start rows (some 4) matches ⟨[_, _, _], .finished _⟩

/-- A parameter and a column both contain "now". Only the parameter
uses a saved result. The ordinary filter discards rows before projection. -/
private def scan : Query where
  sources := [⟨.inner, .table 0, none⟩]
  filter := some (.column 1)
  aggregate := false
  groupBy := []
  columns := [.scalar (.date .unixepoch (.cons (.parameter 1) .nil)),
    .scalar (.date .unixepoch (.cons (.column 0) .nil))]
  names := ["a", "b"]
  orderBy := []
  offset := 0
  limit := none

#guard match scan.stepProjection { EvalContext.plain 0 with parameters := now } with
  | some p =>
    let inputs := [now ++ [.integer 0], now ++ [.integer 1],
      [.integer 2440588, .integer 1], now ++ [.integer 1]]
    (p.deliver source .stream start inputs).rows ==
      [pair 0, [.integer 0, .integer 43200], [.integer 0, .integer 2]]
  | none => false

#guard ({ scan with offset := 1 }.stepProjection (.plain 0)).isNone
#guard ({ scan with limit := some 1 }.stepProjection (.plain 0)).isNone
#guard ({ scan with filter := some (.now .timestamp) }.stepProjection (.plain 0)).isNone
end StepDeliveryExamples
