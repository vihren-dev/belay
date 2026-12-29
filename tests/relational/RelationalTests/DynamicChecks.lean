import RelationalTests.Dynamic

set_option doc.verso true

/-! Kernel reduction, dynamic grouping and coverage checks on real programs. -/
namespace DynamicClient.Checks
open BelayFoundations Exec Belay.Relational

/-- Numeric ranking with genuine ties. -/
def asc : Order.Ranking Nat := ⟨Nat.le,Nat.le_total,Nat.le_trans⟩
/-- Use the same numeric comparison for ranking and execution. -/
instance : DecidableRel asc.le := fun x y => inferInstanceAs (Decidable (x ≤ y))

/-- The order of IDs distinguishes stability from sortedness alone. -/
def three := Family.ofList [2,1,1]

/-- The reduction law lets the kernel check stable sorting on an explicit layout. -/
example : (Order.realize asc three three.occurrences (.refl _)).view.occurrences.map
    Occurrence.key = [1,2,0] := by
  rw [Order.realize_compute]
  decide

/-- Equal payloads at IDs 0 and 1 still denote distinct occurrences. -/
def source (n : Nat) := (Family.ofList [0,0,1,2,3,4]).restrict fun o => o.key < n

/-- Labels 0,1,2 tie for first. Labels 3,4 form the next peer block. -/
abbrev rank := asc.onKey fun o : Occurrence Nat Nat => o.value / 3

/-- The dependent route fixes the interface before the input length is known. -/
def typed := direct source (Display id rank)

/-- Execute the same program for each input length, class code and permutation code. -/
def result (n p t : Nat) : End (Output Nat Nat Nat) := run (world n [(0,p)] t) (program id rank source)

/-- Preserve gaps as distinct outcomes while projecting source IDs. -/
def ids (n p t : Nat) := match result n p t with
  | .value ys => some (ys.map fun (o : Occurrence Nat (Occurrence Nat Nat)) => o.value.key)
  | .gap _ => none

/-- Count distinct lists of source IDs in a bounded sweep. -/
def sweep (n count : Nat) :=
  ((List.range 2).flatMap fun p => (List.range count).map (ids n p)).eraseDups

/-- Compare against the global permutation decoder before peer compression. -/
def baseline (n count : Nat) :=
  ((List.range 2).flatMap fun p =>
    let r := Keys.representatives (Keys.chooseMod id (source n) [(0,p)])
    (List.range count).map fun t =>
      some ((arrange rank r t).view.rows.map Occurrence.key)).eraseDups

/-- Bound after choosing representatives. It can depend on that choice in general. -/
def budget (n p : Nat) :=
  Order.Peers.bound rank (Keys.representatives (Keys.chooseMod id (source n) [(0,p)]))

/- The number of layouts grows only inside peer blocks. Two possible
representatives for the first class double the display count from length two. -/
#guard ((List.range 7).map fun n => (n,budget n 0,(sweep n (budget n 0)).length)) ==
  [(0,1,1),(1,1,1),(2,1,2),(3,2,4),(4,6,12),(5,6,12),(6,12,24)]
#guard (sweep 4 6).length == 12
#guard (sweep 6 12).length == 24
#guard (baseline 6 120).length == 24
#guard (baseline 6 120).all (sweep 6 12).contains
#guard ids 0 42 17 == some []
#guard ids 4 1 0 == some [1,2,3]

/-- At fixed input, sharing the codes shares the whole typed display. -/
example (n p t : Nat) :
    run (world n [(0,p)] t) (program id rank source) =
    .value (decode id (source n) rank [(0,p)] t).2.val := rfl

/-- Eliminate the real sort once to reduce the entire dynamic example in the kernel. -/
example : ids 4 1 0 = some [1,2,3] := by
  unfold ids result
  rw [program_run]
  simp only [decode]
  erw [Order.Peers.arrange_view rank,Order.Peers.base,Order.realize_compute]
  decide

/-- Source ID 1 survives removing ID 0, yet position 1 now denotes ID 2. -/
def picked (removeFirst : Bool) :=
  let r := (Family.ofList [0,0,0]).restrict fun o => !removeFirst || o.key != 0
  (Keys.representatives (Keys.chooseMod id r [(0,1)])).rows.map Occurrence.key

/-- Reuse of a position code across input changes can change the selected ID. -/
example : picked false = [1] ∧ picked true = [2] := by decide

/- With code 2, the relative order of 0 and 2 depends on the presence of 3. -/
#guard ids 3 0 2 == some [0,2]
#guard ids 4 0 2 == some [2,3,0]

/- Resolve the larger display once and filter it to keep the surviving order. -/
#guard (ids 4 0 2).map (fun xs => xs.filter (· != 3)) == some [2,0]

/-- A change of representative changes the number of legal layouts.
ID 1 ranks after the other rows. Selecting ID 0 makes all three peers. -/
abbrev varying := asc.onKey fun o : Occurrence Nat Nat => if o.key = 1 then 1 else 0

/-- Recompute the bound after the class choice, before trying any order. -/
def dependentSweep (p : Nat) :=
  let r := Keys.representatives (Keys.chooseMod id (source 4) [(0,p)])
  (List.range (Order.Peers.bound varying r)).map fun t =>
    match run (world 4 [(0,p)] t) (program id varying source) with
    | .value ys => some (ys.map fun (o : Occurrence Nat (Occurrence Nat Nat)) => o.value.key)
    | .gap _ => none

#guard (dependentSweep 0).length == 6
#guard (dependentSweep 1).length == 2
#guard ((dependentSweep 0 ++ dependentSweep 1).eraseDups).length == 8
#guard (dependentSweep 1).all (fun ys => ys.bind List.getLast? == some 1)

end DynamicClient.Checks
