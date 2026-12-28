import BelayFoundations.Replay
import BelayFoundations.Search.Proof

set_option doc.verso true

/-! Check budgeted search, interruption and resumption. An interrupted or
incomplete search must retain alternatives and leave residual claims available
for proof even when no complete finder is available. -/

namespace SearchClient
open BelayFoundations Exec Search Interactive

/-- Two independent bits. -/
abbrev Bits : Interface := ⟨Bool,fun _ => Bool⟩
/-- Each assignment uses the same answer across repeated reads. -/
def world (x y : Bool) : World Bits := fun q => if q then y else x
/-- Both unequal pairs matter even when single reads look complete. -/
def rest := [world false true,world true false,world true true]
/-- The declared finite domain. -/
def worlds := world false false :: rest
/-- A seven-node tree with one successful unequal pairing. -/
def pair : Program Bits (Option Bool) :=
  .ask false fun x => .ask true fun y => .ret (some (!x && y))
/-- No previous observations. -/
def seed := beginFinite (world false false) rest pair
/-- Resolve all supported answers at each node. -/
def finder := bounded (I := Bits) worlds 64 64

/-! {name}`Search.advance` with {name}`Search.bounded` must produce the same
four leaves for every split of the seven-node budget. -/
#guard (List.range 8).all fun n =>
  let work := advance finder (7-n) (advance finder n seed)
  finished work && work.done.length == 4 &&
    work.done.map (·.body) == [.value (some false),.value (some false),
      .value (some true),.value (some false)]

/-- The diagonal samples cannot cover the full domain supplied to {name}`Search.bounded`. -/
example : ¬ (∀ w : World Bits, w ∈ [world false false,world true true] ↔ w ∈ worlds) := by
  intro h
  have m := (h (world false true)).mpr (by simp [worlds,rest])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e
  · have := congrFun e true; contradiction
  · have := congrFun e false; contradiction

/-- {name}`Search.validate` must run the actual handler even for an admissible world. -/
def checkPair (w : World Bits) :=
  match validate (I := Bits) (fun _ => True) pair (· = some true) w with
  | .verified _ => true
  | .unknown _ => false

/-! {name}`Search.validate` rejects the false candidate and accepts the true one. -/
#guard !checkPair (world true true) && checkPair (world false true)

/-- Interrupt mid-scan. No children are published until the retry. -/
def interrupted := advance (bounded (I := Bits) worlds 2 64) 100 seed
/-! {name}`Search.bounded` must park the parent on a generation limit.
{name}`Search.retry` must recover every alternative with the larger budget. -/
#guard interrupted.parked.map (·.1) == [.generation 2] && interrupted.done.isEmpty
#guard (advance finder 7 (retry interrupted)).done.length == 4

/-- A two-way root, then three answers on the first branch and a one-node sibling. -/
abbrev Questions : Interface := ⟨Bool,fun _ => Nat⟩
/-- Supply either the branch tag or its dependent payload. -/
def branch (tag payload : Nat) : World Questions := fun q => if q then payload else tag
/-- Distinct fan-out exceeds two only under the first child. -/
def others := [branch 0 1,branch 0 2,branch 1 0]
/-- Only one branch needs the second request. -/
def tree : Program Questions Nat :=
  .ask false fun tag => if tag = 0 then .query true else .ret 42
/-- Three ticks pay for the root, a capped expansion and the successful sibling. -/
def parked := advance (bounded (I := Questions) (branch 0 0 :: others) 64 2) 3
  (beginFinite (branch 0 0) others tree)
/-! {name}`Search.advance` must continue to a ready sibling after hitting a fan-out
limit. {name}`Search.retry` restores the parked branch alongside the sibling result. -/
#guard parked.parked.map (·.1) == [.fanout 3] && parked.done.map (·.body) == [.value 42]
#guard (advance (bounded (I := Questions) (branch 0 0 :: others) 64 64) 4
  (retry parked)).done.map (·.body) == [.value 2,.value 1,.value 0,.value 42]

/-- Three distinct statuses must coexist without certifying a negative. -/
def mixed : Program Questions (Option Nat) := .ask true fun v =>
  if v = 0 then .gap "unknown" else if v = 1 then .ret none else .ret (some v)
/-- Stop before reaching the successful leaf. -/
def paused := advance (bounded (I := Questions) (branch 0 0 :: others) 64 64) 3
  (beginFinite (branch 0 0) others mixed)
/-! {name}`Search.advance` must keep a gap distinct from a mismatch and pending work. -/
#guard paused.done.map (·.body) == [.value none,.gap "unknown"] && paused.todo.length == 1

/-- An unbounded question has no finite enumeration without more information. -/
def input : Program Questions Nat := .query false
/-- {name}`Search.finish` exposes the unresolved read as a proof obligation.
Discharge it for every assignment by evaluating the single read. -/
theorem handoff : Must (fun _ => True) [] input (fun o => ∃ n, o = .value n) := by
  apply Search.finish (unavailable "missing reading") input []
    (show Sat (I := Questions) (fun _ => True) [] from
      ⟨branch 0 0,trivial,by simp [Agrees]⟩) 1
  · intro t h; contradiction
  · intro t h
    change t ∈ [_] at h
    rw [List.mem_singleton] at h
    subst t
    exact fun w _ _ => ⟨w false,rfl⟩
end SearchClient

namespace SearchClient
open BelayFoundations Exec Search

/-- Two rejected assignments still consume both units before a matching world
can be read. {name}`Search.bounded` applies the cap before inspecting the third assignment. -/
example : (bounded (I := Bits) worlds 2 64).next [⟨false,true⟩] true =
    .error (.generation 2) := rfl

/-- {name}`Search.bounded` shares a child for identical answers from two worlds. -/
example : (bounded (I := Bits) worlds 4 1).next [⟨false,true⟩] false =
    .ok [true] := rfl

/-! {name}`Search.advance` must spend exactly one node to expand the root. -/
#guard (advance finder 0 seed).todo.length == 1 && (advance finder 1 seed).todo.length == 2

/-! The diagonal samples for {name}`Search.bounded` cover each bit separately
despite missing both off-diagonal pairs. -/
#guard ([false,true].all fun q => [world false false q,world true true q] == [false,true])
end SearchClient
