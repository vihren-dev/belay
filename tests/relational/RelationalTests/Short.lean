import BelayRelational.Aggregate.Laws

set_option doc.verso true

/-! Independent finite enumeration with a fresh left fold per frame. -/
namespace Short
open Belay.Relational.Aggregate

/-- Include absence, cancellation, present zero and positive contributions. -/
def inputs : Nat → List (List (Option Int))
  | 0 => [[]]
  | n+1 => [none,some (-2),some 0,some 3].flatMap fun x => (inputs n).map (x :: ·)

/-- Recompute without using the library's slice, update, or summary functions. -/
def fresh (xs : List (Option Int)) : Int × Nat :=
  xs.foldl (fun s x => match x with
    | none => s
    | some v => (s.1+v,s.2+1)) (0,0)

/-- Exercise both raw results and a fused projection. -/
def checkShort : Bool := (List.range 7).all fun n => (inputs n).all fun xs =>
  (List.range 8).all fun pre =>
    let expected := (List.range n).map fun i => fresh ((xs.take (i+1)).drop (i-pre))
    let swap := fun s : Acc => (s.2,s.1)
    (rolling pre xs.toArray).toList == expected &&
      (rollingWith swap pre xs.toArray).toList == expected.map swap

#guard checkShort
#guard ((List.range 7).map fun n => (inputs n).length * 8).sum == 43688
end Short
