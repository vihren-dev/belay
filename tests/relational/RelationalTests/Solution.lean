import BelayRelational.Aggregate.Laws
import BelayRelational.Demand.Laws
import BelayRelational.Order.Laws

set_option doc.verso true

/-! Integrated checks for nullable pages, regional choices and rolling sums. -/
namespace Solve
open BelayFoundations Exec Belay.Relational
open Belay.Relational.Aggregate

/-- Only examine the permitted prefix of the already ordered feed. -/
def page (xs : List (Option Nat)) (d n : Nat) :=
  Order.windowPage Option.isSome xs d n

/-- A suffix of missing values cannot displace a present value from a page. -/
theorem page_slice (present : List Nat) (trailing : List (Option Nat))
    (h : ∀ a ∈ trailing, a = none) (d n : Nat) :
    page (present.map some ++ trailing) d n = ((present.map some).drop d).take n :=
  Order.slice_filter_blocks _ _ _ (by simp) (by simpa using h) d n

/-- Even a malformed feed cannot leak a missing key. -/
theorem page_present (xs : List (Option Nat)) (d n : Nat) :
    ∀ a ∈ page xs d n, a.isSome :=
  Order.page_present _ _ _ _

/-- Regional questions have independent identities. Contracts constrain answers. -/
abbrev I : Interface := ⟨Nat, fun _ => Bool⟩

/-- Larger sales totals come first. -/
def desc : Order.Ranking Nat := ⟨(· ≥ ·), fun x y => Nat.le_total y x,
  fun h g => Nat.le_trans g h⟩

/-- Use ordinary natural number comparison. -/
instance : DecidableRel desc.le := fun x y => inferInstanceAs (Decidable (y ≤ x))

/-- Read both positions from one deferred ranking. -/
def region (x y : List Nat) :=
  Demand.observe (Order.rankTwo desc x.sum y.sum) id Bool.not

/-- Each unresolved region requests its own answer. -/
def ranks (x y u v : List Nat) : Program I ((Bool × Bool) × (Bool × Bool)) :=
  Demand.pair 0 (region x y) 1 (region u v)

/-- Independent reference with a right-favoring tie bit. -/
def order (x y : List Nat) (b : Bool) :=
  let right := if x.sum = y.sum then b else decide (x.sum < y.sum)
  (right,!right)

/-- Each region follows the reference comparison under either tie answer.
Proof sketch. Split on both comparisons to isolate strict and equal totals. -/
theorem region_eval (x y : List Nat) (b : Bool) :
    (region x y).eval b = order x y b := by
  simp only [region, Demand.eval_observe, Order.rankTwo, desc, order, id_eq]
  by_cases a : x.sum ≥ y.sum
  · by_cases c : y.sum ≥ x.sum
    · simp [show x.sum = y.sum by omega,Deferred.eval]
    · simp [a,c,show x.sum ≠ y.sum by omega,show ¬ x.sum < y.sum by omega,Deferred.eval]
  · simp [a,show x.sum ≠ y.sum by omega,show x.sum < y.sum by omega,Deferred.eval]

/-- Arbitrary worlds resolve both regions at the correct sites. -/
theorem ranks_run (x y u v : List Nat) (w : World I) :
    run w (ranks x y u v) = .value (order x y (w 0), order u v (w 1)) := by
  simp [ranks,region_eval]

/-- The possible regional rankings are exactly those produced by allowed answer pairs.
Proof sketch. Project the two sites from a witness world. For the converse,
assign the first answer to site zero and the second to all other sites. -/
theorem policies (x y u v : List Nat) (p : Bool → Bool → Prop) (o : End ((Bool × Bool) × (Bool × Bool))) :
    Outcomes (fun w : World I => p (w 0) (w 1)) (ranks x y u v) o ↔
      ∃ a b, p a b ∧ o = .value (order x y a, order u v b) := by
  unfold ranks
  rw [Demand.pair_policy _ _ _ _ _ p]
  · simp only [region_eval]
  · intro a b
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨h₁,h₀⟩ := agrees_cons.mp h
      rwa [h₁,(agrees_cons.mp h₀).1] at hw
    · intro h
      exact ⟨fun i => if i = 0 then a else b,h,by simp [Agrees]⟩

/-- All four assignments are available without synchronization. -/
theorem ranks_all (x y u v : List Nat) (o : End ((Bool × Bool) × (Bool × Bool))) :
    Outcomes (fun _ => True) (ranks x y u v) o ↔
      ∃ a b, o = .value (order x y a,order u v b) := by
  simpa using policies x y u v (fun _ _ => True) o

/-- Synchronization restricts the answer pairs to the diagonal.
Proof sketch. Specialize the policy characterization to equality. -/
theorem ranks_sync (x y u v : List Nat) (o : End ((Bool × Bool) × (Bool × Bool))) :
    Outcomes (fun w : World I => w 0 = w 1) (ranks x y u v) o ↔
      ∃ a, o = .value (order x y a,order u v a) := by
  simpa using policies x y u v Eq o

/-- Opposite winners are impossible when both regions tie and synchronize. -/
theorem winners_agree (x y u v : List Nat) (h : x.sum = y.sum) (k : u.sum = v.sum)
    (a b : Bool × Bool) (ho : Outcomes (fun w : World I => w 0 = w 1) (ranks x y u v) (.value (a,b))) :
    a.1 = b.1 := by
  obtain ⟨i,hi⟩ := (ranks_sync _ _ _ _ _).mp ho
  simp [order,h,k] at hi
  rw [hi.1,hi.2]

/-- The client owns SQL empty-sum behavior. -/
def finish (s : Acc) : Option Int × Nat :=
  (if s.2 = 0 then none else some s.1, s.2)

/-- Emit final answers in the verified loop. -/
def windows (p : Nat) (xs : Array (Option Int)) := rollingWith finish p xs

/-- Direct nullable frame semantics for the full result. -/
theorem windows_correct (p : Nat) (xs : Array (Option Int)) :
    (windows p xs).toList = (List.range xs.size).map fun i =>
      let vs := ((xs.toList.take (i+1)).drop (i-p)).filterMap id
      (if vs = [] then none else some vs.sum, vs.length) := by
  rw [windows,rollingWith_correct]
  simp [reference,frame,Order.slice,summarize,finish,Function.comp_def]

end Solve
