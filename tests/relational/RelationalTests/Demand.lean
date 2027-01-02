import RelationalTests.Solution
import RelationalTests.Feed

set_option doc.verso true

/-! Value equality, suffix independence, and demand are different obligations. -/
namespace Solve
open BelayFoundations Exec Belay.Relational

/-- Count actual site IDs in encounter order, following the supplied world. -/
def path {A : Type} (w : World I) : Program I A → List Nat
  | .ask q k => q :: path w (k (w q))
  | .ret _ | .gap _ => []

/-- Every tied region asks once. Strict regions ask nothing. The first
region precedes the second even when both tie. Proof sketch. Split by
the two comparisons in each region and reduce the resulting trees. -/
theorem ranks_path (x y u v : List Nat) (w : World I) :
    path w (ranks x y u v) =
      (if x.sum = y.sum then [0] else []) ++ (if u.sum = v.sum then [1] else []) := by
  simp only [ranks,region,Demand.pair,Demand.lower,Demand.observe,Order.rankTwo,desc]
  by_cases a : x.sum ≥ y.sum <;> by_cases b : y.sum ≥ x.sum <;>
    by_cases c : u.sum ≥ v.sum <;> by_cases e : v.sum ≥ u.sum <;>
    simp [a,b,c,e,Deferred.map,Deferred.demand,Program.query,Program.bind,path] <;>
    (repeat first | split | omega | rfl)

/-- Arbitrary suffixes after the requested end give the same answer,
even for a malformed prefix. Proof sketch. Bound the take before dropping. -/
theorem page_prefix (xs ys zs : List (Option Nat)) (d n : Nat) (len : xs.length = d+n) :
    page (xs ++ ys) d n = page (xs ++ zs) d n := by
  simp only [page,Order.windowPage,Order.cut_eq,List.take_drop,← len,List.take_left]

/-- On every feed the measured walk gives the exact answer. The source-cell
bound is zero at limit zero and otherwise at most offset plus length.
At most the length many predicates run. Proof sketch. Apply the structural
walk invariant and bound both minima by their second arguments. -/
theorem page_work (xs : List (Option Nat)) (d n : Nat) :
    let t := Feed.walk Option.isSome xs d n
    t.rows = page xs d n ∧ t.visits ≤ (if n = 0 then 0 else d+n) ∧ t.calls ≤ n := by
  obtain ⟨eq,v,c⟩ := Feed.measured Option.isSome xs d n
  have same : Feed.page Option.isSome xs d n = page xs d n := by
    by_cases zero : n = 0 <;> simp [Feed.page,page,Order.windowPage,Order.cut,zero]
  exact ⟨eq.trans same,by rw [v]; split <;> omega,by rw [c]; omega⟩

/-- The guarded eviction index is strictly earlier than the one incoming
index at every iteration. There is no eviction at the width boundary. -/
theorem reads (pre size i : Nat) (hi : i < size) :
    let offsets := (if pre < i then [i-pre-1] else []) ++ [i]
    offsets.length = (if pre < i then 2 else 1) ∧
    offsets.Nodup ∧ ∀ j ∈ offsets, j < size := by
  dsimp only
  split <;> simp <;> omega

/-- An interleaved missing row uses a position. Filtering the whole list
before the cut would leak the suffix value. -/
example : page [none,some 99999] 0 1 = [] := by decide
/-- A missing suffix must leave a present first row visible. -/
example : page [some 99999,none] 0 1 = [some 99999] := by decide

end Solve
