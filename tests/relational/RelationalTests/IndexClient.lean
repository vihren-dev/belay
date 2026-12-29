import BelayRelational.Index.Laws
import BelayRelational.Order.Laws
import BelayRelational.Demand.Laws
import BelayRelational.Observation.Laws

set_option doc.verso true

/-! Adversarial buckets, sparse occurrences, uncertainty and bounded workload checks. -/
namespace IndexClient
open BelayFoundations Exec Belay.Relational
open Belay.Relational.Index

/-- Deliberately force unequal keys into the same physical hash slot. -/
structure BadHash where
  /-- Distinguish keys even though their hash codes agree. -/
  n : Nat
  deriving DecidableEq

/-- Constant hashing tests that actual key equality is still consulted. -/
instance : Hashable BadHash := ⟨fun _ => 0⟩

#guard probe (build BadHash.mk [2,3,2,1]) ⟨2⟩ == [2,2]
#guard probe (build BadHash.mk [2,3,2,1]) ⟨4⟩ == []
#guard probe (build id ([] : List Nat)) 0 == []

/-- A coarse logical key intentionally merges a missing value with zero. -/
def key (a : Option Nat) := a.getD 0

/-- Strict equality ignores missing values. -/
def strict (a b : Option Nat) := a.isSome && a == b

/-- Rechecking removes both missing-value and coarse-key false positives. -/
theorem covers : Keys.Covers (fun a b => strict a b) key key := by
  intro a b h
  exact congrArg key (eq_of_beq (Bool.and_eq_true_iff.mp h).2)

/-- A different predicate can share exactly the same table. -/
def sample := build key [some 0,none,some 0,some 1]

#guard probe sample 0 == [some 0,none,some 0]
#guard lookup sample 0 (strict (some 0)) == [some 0,some 0]
#guard lookup sample 0 (strict none) == []
#guard lookup sample 0 (· == none) == [none]
#guard anti sample key strict [none,some 0,some 3] == [none,some 3]

/-- A projected count cannot answer an arbitrary residual predicate. -/
example : ¬ Summary.Enough (fun xs => (Keys.members key xs 0).length)
    (fun xs => xs.countP (strict (some 0))) := by
  intro h
  have := h [none] [some 0] rfl
  contradiction

/-- Two genuine candidates out of order preserve existence and change first. -/
example : [1,2].any (· > 0) = [2,1].any (· > 0) ∧
    [1,2].find? (· > 0) ≠ [2,1].find? (· > 0) := by decide

/-- Repetition can preserve existence and break multiplicity. -/
example : [1,1].any (· == 1) = [1].any (· == 1) ∧
    [1,1].countP (· == 1) ≠ [1].countP (· == 1) := by decide

/- Dropping the sole blocker produces an incorrect negative. -/
#guard anti (build id ([] : List Nat)) id (· == ·) [1] !=
    [1].filter (fun a => !([1].any (a == ·)))

/-- A realized order is supplied before the build. Positions 1 and 3 survive. -/
def right := (Family.ofList [9,4,8,4]).select (· == 4)

/-- Join in the sequence supplied by any legal layout. -/
def paired (o : Order.Layout right BelayFoundations.Order.free []) :=
  let f := id (α := Nat) ∘ (@Occurrence.value Nat Nat)
  joinFamily (Family.ofList [4,4]) o.view id id (· == ·)
    (build f o.view.occurrences) (valid_build f o.view.occurrences)

/-- Both equal left values pair with both equal right values in layout order. -/
def reverseRight := Order.layout right right.occurrences.reverse (List.reverse_perm _)
    BelayFoundations.Order.free []
    (List.pairwise_of_forall (by simp [BelayFoundations.Order.free]))
    (by simp [BelayFoundations.Order.Pinned])

#guard (paired reverseRight).domain.ids.map (fun ij => (ij.1,ij.2)) ==
  [(0,3),(0,1),(1,3),(1,1)]

/-- Stable partition, local key, and whether to flip the local key at this site. -/
abbrev Row := Nat × Bool × Bool

/-- The same bit can affect both sides of the comparison. -/
def resolve (w : Bool) (x : Row) := (x.1, x.2.1 != (x.2.2 && w))

/-- The partition is stable across all assignments. -/
def partition (x : Row) := x.1

/-- The residual comparison runs in the current assignment. -/
def equalAt (w : Bool) (x y : Row) := resolve w x == resolve w y

/-- Projection of resolved equality yields the coverage proof. -/
theorem stable (w : Bool) :
    Keys.Covers (fun x y => equalAt w x y) partition partition := by
  intro x y h
  have e : resolve w x = resolve w y := eq_of_beq h
  change (resolve w x).1 = (resolve w y).1
  rw [e]

/-- One shared question for the complete join. -/
abbrev Site : Interface := ⟨Unit, fun _ => Bool⟩

/-- Turn the rule into a reader using the supplied table. -/
def indexed (xs : List Row) (table : Table Nat Row) : Program Site (List (Row × Row)) :=
  Demand.lower () (.pending fun b =>
    (joinRule partition partition (equalAt b) (stable b) xs).decode table)

/-- Nested expansion is the direct reference on unresolved input. -/
def scan (xs ys : List Row) : Program Site (List (Row × Row)) :=
  Demand.lower () (.pending fun b =>
    xs.flatMap fun x => (ys.filter (equalAt b x)).map (Prod.mk x))

/-- Shared choices are preserved for every input and admissibility policy. -/
theorem outcomes (xs ys : List Row) (ok : World Site → Prop) (o : End (List (Row × Row))) :
    Outcomes ok (indexed xs (build partition ys)) o ↔ Outcomes ok (scan xs ys) o := by
  apply Observation.transfer
  intro w _
  exact congrArg End.value ((joinRule partition partition (equalAt (w ()))
    (stable (w ())) xs).sound ys)

/-- Resolving the index key in a previous world can hide a new match. -/
def stale := build (resolve false) [(0,true,true)]

#guard lookup stale (0,false) (equalAt true (0,false,false)) == []
#guard [(0,true,true)].filter (equalAt true (0,false,false)) == [(0,true,true)]

/-- Enumerate right rows that require the residual predicate for a full join.
The cardinality excludes building, hashing, probes and output allocation. -/
def work (key : Nat → Nat) :=
  let xs := List.range 64
  let ys := (List.range 4096).map (· % 64)
  let m := build key ys
  let candidates := (xs.map fun x => (probe m (key x)).length).sum
  let result := Index.join m key (· == ·) xs
  (candidates, result.length)

#guard work id == (4096,4096)
#guard work (· % 8) == (32768,4096)
#guard work (fun _ => 0) == (262144,4096)

end IndexClient
