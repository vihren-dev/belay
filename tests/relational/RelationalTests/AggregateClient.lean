import BelayRelational.Aggregate.Laws
import BelayRelational.Index.Laws
import BelayRelational.Demand.Laws
import BelayRelational.Observation.Laws

set_option doc.verso true

/-! Clients own presentation, ordered partition selection and choice policy. -/
namespace AggregateClient
open BelayFoundations Exec Belay.Relational Aggregate

/-- Client policy for SUM and COUNT of contributing values. -/
def finish (s : Acc) : Option Int × Nat :=
  (if s.2 = 0 then none else some s.1, s.2)

/-- A specification phrased directly in terms of values in each selected slice. -/
def direct (pre : Nat) (xs : List (Option Int)) :=
  (List.range xs.length).map fun i =>
    let vs := (Order.slice xs (i-pre) (i+1)).filterMap id
    (if vs = [] then none else some vs.sum, vs.length)

/-- Every presented result agrees with the independent reference, including NULLs. -/
theorem windows (pre : Nat) (xs : Array (Option Int)) :
    (rollingWith finish pre xs).toList = direct pre xs.toList := by
  rw [rollingWith_correct]
  simp [reference,direct,frame,summarize,finish,Function.comp_def]

/-- The original two-pass presentation has exactly the same complete result. -/
theorem mapped (pre : Nat) (xs : Array (Option Int)) :
    ((rolling pre xs).map finish).toList = direct pre xs.toList := by
  rw [← emit_fusion,windows]

/-- Any resolved input program can use the loop as an Observation decoder. -/
def windowRule (pre : Nat) :
    Observation.Rule (fun xs : List (Option Int) => xs.toArray) (direct pre) :=
  ⟨fun xs => (rollingWith finish pre xs).toList, fun xs => by simpa using windows pre xs.toArray⟩

/-- Results agree under every restriction of the original shared world. -/
theorem chosen {I : Interface} (q : I.Q) (xs : Deferred (I.A q) (List (Option Int)))
    (pre : Nat) (ok : World I → Prop) (o : End (List (Option Int × Nat))) :
    Outcomes ok ((windowRule pre).read (Demand.lower q (xs.map List.toArray))) o ↔
      Outcomes ok (Demand.lower q (xs.map (direct pre))) o := by
  apply Observation.transfer
  intro w _
  rw [Demand.lower_run, Deferred.eval_map]
  apply (windowRule pre).run_read _ _ (xs.eval (w q))
  simp

/-- Use an indexed partition of a realized order. The direct side filters
the same layout through Keys and recomputes every frame. -/
theorem partitioned {I A K : Type} [DecidableEq K] [Hashable K]
    {r : Family I A} {p : BelayFoundations.Order.Strict I} {pins}
    (o : Order.Layout r p pins) (key : A → K) (k : K) (value : A → Option Int) (pre : Nat) :
    let m := Index.build (key ∘ Occurrence.value) o.view.occurrences
    let part := Index.fiber o.view key m (Index.valid_build _ _) k
    (rollingWith finish pre (part.rows.map value).toArray).toList =
      direct pre ((o.partition key k).view.rows.map value) := by
  dsimp only
  rw [Index.fiber_eq,windows, List.toList_toArray]
  rfl

/- Optional inputs distinguish no contributors from a nonempty zero. -/
#guard rollingWith finish 1 #[none,some 2,some (-2),none,none] ==
  #[(none,0),(some 2,1),(some 0,2),(some (-2),1),(none,0)]
#guard rolling 0 #[some 3,none,some (-5)] == #[(3,1),(0,0),(-5,1)]
#guard rolling 50 #[some 2,some 2,none] == #[(2,1),(4,2),(4,2)]
#guard rolling 0 #[] == #[]
#guard rolling 1 #[some 9223372036854775807,some 1] ==
  #[(9223372036854775807,1),(9223372036854775808,2)]

/-- Subtracting a value that was never present corrupts the state. -/
example : leave (summarize []) (some 1) ≠ summarize [] := by decide

/-- A whole-partition sum does not suffice for the sequence of rolling states. -/
example : ¬ Summary.Enough summarize (reference 0) := by
  intro h
  have e := h [some 1,some 2] [some 2,some 1] (by decide)
  exact (by decide : reference 0 [some 1,some 2] ≠ reference 0 [some 2,some 1]) e

end AggregateClient
