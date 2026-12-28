import BelayFoundations.Tracked
import BelayFoundations.Collection.Request
import BelayFoundations.Laws.Collection

set_option doc.verso true

/-! Test deferred collections with duplicate elements and uncertain order.
Compare known and pending observations, then check whether tracked reads
permit reuse after a change to the world. -/

namespace FoundationTests.Collections
open BelayFoundations Exec Deferred

private def deck : Collection Bool Nat :=
  .shuffled [1,1,2] (fun rev => if rev then [2,1,1] else [1,1,2]) (by
    intro rev
    cases rev
    · exact .refl _
    · exact (List.perm_middle (a := 2) (l₁ := [1,1]) (l₂ := [])).symm)

private def ones := deck.tail.keep (.known (· == 1))

/-- {name}`Collection.tail` preserves exact cardinality despite uncertain order,
while {name}`Collection.keep` must distinguish the two remainders. -/
example : deck.tail.count = .known 2 ∧ ones.count.eval false = 1 ∧ ones.count.eval true = 2 :=
  ⟨rfl,rfl,rfl⟩

/-- {name}`Collection.tail` on empty input saturates even under repeated removal. -/
example : (Collection.ofList (known [] : Deferred Bool (List Nat))).tail.tail.count = .known 0 :=
  rfl

/-- {name}`demand` skips an unused saved gap for known counts and propagates it
for a pending head, with the original diagnostic intact. -/
example (I : Interface) (w : World I) :
    run w (deck.tail.count.demand (.gap "order")) = .value 2 ∧
    run w (deck.first.demand (.gap "order")) = .gap "order" := ⟨rfl,rfl⟩

private abbrev switches : Interface := ⟨Bool, fun _ => Bool⟩
private def lookup : Embedding Bool switches := ⟨id, fun _ _ h => h⟩

/-- {name}`joint_demand` evaluates head and filtered count using the same typed
request, so one world cannot mix the two arrangements. -/
example (c : Contract (World switches) Unit) (w : World switches) (hw : c.valid w) :
    run w (deck.first.demand (lookup.request true)) = .value (deck.first.eval (w true)) ∧
    run w (ones.count.demand (lookup.request true)) = .value (ones.count.eval (w true)) :=
  joint_demand (request_coherent c lookup true) _ _ _ hw

private def projected := deck.tail.project (.pending fun rev n => if rev then n + 1 else n)

/-- {name}`Collection.project`, membership, multiplicity and aggregation all share
the same index. The probe varies with the projection and counts both copies when reversed. -/
example (rev : Bool) :
    (projected.contains (.pending fun x => if x then 2 else 1)).eval rev = true ∧
    (projected.multiplicity (.pending fun x => if x then 2 else 1)).eval rev =
      (if rev then 2 else 1) ∧
    (projected.aggregate (.known (· + ·)) 0).eval rev = (if rev then 4 else 3) := by
  cases rev <;> exact ⟨rfl,rfl,rfl⟩

open scoped Collection.Laws in
/-- The scoped {name}`Collection.Laws.keep_count` and projection rules reduce a
pipeline over an arbitrary opaque source to a single predicate on its bag. -/
example (v : Collection Bool Nat) (f : Deferred Bool (Nat → Nat)) (x : Bool) :
    ((v.project f).keep (.known (· == 1))).count.eval x =
      v.amount (fun a => f.eval x a == 1) x := by simp [Function.comp_def]

private def branchRead : Tracked switches Bool :=
  (Tracked.read (I := switches) false).andThen fun flag =>
    if (flag : Bool) then Tracked.read true else Tracked.constant false

private def saved := branchRead.save (fun _ => True) (fun _ => false) trivial
private def compareAnswers : Tracked.Comparison switches :=
  Tracked.exactComparison

/-- {name}`Tracked.Cache.refresh` must invalidate on a controlling change,
including when the new value is equal but the trace has changed. -/
example : saved.hit compareAnswers (fun q => !q) trivial = false ∧
    (saved.refresh compareAnswers (fun q => !q) trivial).result = (false,[false,true]) ∧
    (saved.refresh compareAnswers (fun _ => true) trivial).result = (true,[false,true]) :=
  ⟨rfl,rfl,rfl⟩

/-- {name}`Tracked.Cache.reuse` certifies both value and trace when only the
unread answer changes. The executable comparison must report a hit. -/
example : saved.hit compareAnswers (fun q => q) trivial = true ∧
    branchRead.run.eval (fun q => q) = saved.result :=
  ⟨rfl, saved.reuse compareAnswers _ trivial rfl⟩

/-- {name}`Tracked.Cache.hit` declines reuse if comparison is unavailable even
when both worlds happen to be equal. -/
example : saved.hit ⟨fun _ _ _ => false, by simp⟩ saved.world trivial = false := rfl

/-- {name}`Tracked.bounded` can certify a static overestimate that includes an unused
question. Agreement on the single controlling read already suffices for the value. -/
example (w : World switches) :
    (Tracked.bounded (I := switches) (fun v => v false) [true,false]
      (fun _ _ h => h false (by simp))).run.eval w = (w false, [true,false]) := rfl
end FoundationTests.Collections
