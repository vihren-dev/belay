import BelayRelational.Index.Laws
import BelayRelational.Aggregate.Laws

set_option doc.verso true

/-! Consumer policies. Neither SQL truth nor integer bounds enter the library. -/
namespace Edges
open Belay.Relational BelayFoundations

/-- Use a nullable key to expose the difference between absence and a miss. -/
abbrev Key := Option Nat

/-- Probe only the bucket constructor. No payload or tail is inspected. -/
def hit (t : Index.Table Key Key) (x : Key) := !(Index.probe t x).isEmpty

/-- Every exact-key hit is equivalent to membership, including the missing key.
Proof sketch. Rewrite the bucket to a filter and extract its first witness. -/
theorem hit_iff (ys : List Key) (x : Key) :
    hit (Index.build id ys) x = true ↔ x ∈ ys := by
  rw [hit,Index.valid_build id ys x]
  simp [Keys.members, List.filter_eq_nil_iff]

/-- Share the table and global flags across all probes. -/
structure Prepared where
  /-- Index on the complete right side. -/
  table : Index.Table Key Key
  /-- Empty input admits every probe, even a missing key. -/
  empty : Bool
  /-- A missing right key blocks every negative answer. -/
  blocked : Bool

/-- Build once before visiting the left input. -/
def prepare (ys : List Key) : Prepared :=
  let t := Index.build id ys
  ⟨t,ys.isEmpty,hit t none⟩

/-- Return whether WHERE retains a row and the additional bucket requests.
UNKNOWN and FALSE both drop it. -/
def Prepared.test (r : Prepared) (x : Key) : Bool × List Key :=
  if r.empty then (true,[])
  else if r.blocked || x.isNone then (false,[])
  else (!hit r.table x,[x])

/-- On any right side the empty case wins. Otherwise only a present key
absent from a null-free right side survives. Each row needs at most one probe.
Proof sketch. Rewrite the two hits to membership and split the branches. -/
theorem keep_iff (ys : List Key) (x : Key) :
    (((prepare ys).test x).1 = true ↔ ys = [] ∨ (none ∉ ys ∧ x ≠ none ∧ x ∉ ys)) ∧
    ((prepare ys).test x).2.length ≤ 1 := by
  simp only [Prepared.test,prepare,Bool.or_eq_true,hit_iff,List.isEmpty_iff,Option.isNone_iff_eq_none]
  by_cases a : ys = []
  · simp [a]
  by_cases b : none ∈ ys <;> by_cases c : x = none <;> simp [a,b,c,Bool.eq_false_iff,hit_iff]

/-- Exercise the blocked path on every present key, a miss and a NULL. -/
def blockedFixture : Bool :=
  let ys := (List.range 4096).map some ++ [none]
  let r := prepare ys
  (some 4096 :: ys).all fun x => r.test x == (false,[])

#guard blockedFixture
#guard (prepare []).test none == (true,[])
#guard (prepare [some 1]).test none == (false,[])
#guard (prepare [some 1]).test (some 2) == (true,[some 2])

open Aggregate
/-- Check the range after every contribution to a fresh left-to-right scan. -/
def fits (s : Int) : Bool := -9223372036854775808 ≤ s && s ≤ 9223372036854775807

/-- Each sum after adding a row must fit. An empty input imposes no bounds. -/
def safe (a : Int) : List (Option Int) → Prop
  | [] => True
  | x :: xs => fits (a+x.getD 0) ∧ safe (a+x.getD 0) xs

/-- A missing result here means overflow. Empty-frame finalization uses count separately. -/
def checked (a : Int) : List (Option Int) → Option Int
  | [] => some a
  | x :: xs => if fits (a+x.getD 0) then checked (a+x.getD 0) xs else none

/-- If every partial sum fits, the checked scan returns the exact total.
Proof sketch. Generalize the accumulator and consume one safety premise per row. -/
theorem checked_eq (a : Int) (xs : List (Option Int)) (h : safe a xs) :
    checked a xs = some (a+(summarize xs).1) := by
  induction xs generalizing a with
  | nil => simp [checked,summarize]
  | cons x xs ih =>
    rw [safe] at h
    rw [checked,ite_eq_left h.1,ih _ h.2]
    cases x <;> simp [summarize,Int.add_assoc]

/-- The exact loop agrees with fresh checked frames when every frame prefix
fits. Proof sketch. Fuse the finalizer and apply the scan lemma at each position. -/
theorem rollingWith_checked64_eq (p : Nat) (xs : Array (Option Int))
    (h : ∀ i < xs.size, safe 0 (frame p xs.toList (i+1))) :
    (rollingWith (fun s => some s.1) p xs).toList =
      (List.range xs.size).map fun i => checked 0 (frame p xs.toList (i+1)) := by
  rw [rollingWith_correct,reference,List.map_map,Array.length_toList]
  apply List.map_congr_left
  intro i hi
  simp [checked_eq _ _ (h i (List.mem_range.mp hi))]

/-- Same exact summary, different overflow. No finalizer can restore the lost event. -/
theorem insufficient : ¬ Summary.Enough summarize (checked 0) := by
  intro h
  have wrong := h [some 9223372036854775807,some 1,some (-1)]
    [some 9223372036854775807,some 0,some 0] (by decide)
  revert wrong
  decide

end Edges
