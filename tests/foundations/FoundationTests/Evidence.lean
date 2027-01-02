import BelayFoundations.Replay

set_option doc.verso true

/-! A8. {name}`BelayFoundations.Search.restrict` must respect correlated answers. Unknown support keeps
the constrained history and restarting search rechecks the entire program. -/
namespace EvidenceChecks
open BelayFoundations Exec Search

/-- False asks for x and true asks for y. Neither integer is bounded. -/
abbrev Integers : Interface := ⟨Bool, fun _ => Int⟩

/-- Independent of any samples, impose exactly the zero-sum correlation. -/
def sumOK (w : World Integers) : Prop := w false + w true = 0

/-- The prior fixes y at one. -/
def prior : Hist Integers := [⟨true,1⟩]

/-- Decide all histories consisting of x followed by y and defer other shapes.
A compatible pair constructs a complete world. Incompatibility follows by
substituting both recorded answers into the original correlation. -/
def sumCheck : (h : Hist Integers) → Restriction sumOK h
  | [⟨false,x⟩,⟨true,y⟩] =>
    if h : x + y = 0 then
      .consistent ⟨(fun b => if b then y else x), h,
        agrees_cons.mpr ⟨rfl, agrees_cons.mpr ⟨rfl, by simp [Agrees]⟩⟩⟩
    else
      .inconsistent (by
        rintro ⟨w, hw, ag⟩
        obtain ⟨hx, hy⟩ := agrees_cons.mp ag
        apply h
        rw [← hx, ← (agrees_cons.mp hy).1]
        exact hw)
  | _ => .unknown

/-- The search asks for x, which the evidence-only finder cannot guess. -/
def query : Program Integers Int := Program.query false

/-- Add one typed x answer to the known y. -/
def attempt (x : Int) := Search.restrict query prior (some ⟨false,x⟩) sumCheck

/-- {name}`Update.restart?` cannot schedule a contradictory reading. -/
example : (attempt 5).restart? = none := rfl
/-- {name}`Search.restrict` distinguishes a proven contradiction from unknown support. -/
example : (match attempt 5 with
    | .accepted _ (.inconsistent _) => True
    | .malformed | .accepted _ (.consistent _) | .accepted _ .unknown => False) := by
  exact True.intro
/-- {name}`Update.history` keeps the new reading when support remains undecided. -/
example : (Search.restrict query prior (some ⟨false,5⟩)
    (ok := sumOK) (fun _ => .unknown)).history = ⟨false,5⟩ :: prior := rfl
/-- {name}`Update.history` preserves only the prior if validation failed. -/
example : (Search.restrict query prior none sumCheck).history = prior := rfl

/-- Before adding evidence, the unbounded request stays parked. -/
def unresolved := advance (fromEvidence (I := Integers)) 8 (start (ok := sumOK) query prior
  ⟨fun b => if b then 1 else -1, by unfold sumOK; decide, agrees_cons.mpr ⟨rfl, by simp [Agrees]⟩⟩)

/-! {name}`fromEvidence` must park an unrecorded input without inventing a value. -/
#guard unresolved.blocked.length = 1 && unresolved.done.isEmpty

/-- With compatible evidence, a new frontier evaluates the blocked read
under the same zero-sum constraint. -/
def resumed (x : Int) := (attempt x).restart?.map (advance (fromEvidence (I := Integers)) 8)

/-! After {name}`Update.restart?`, {name}`fromEvidence` can answer a consistent
reading. A contradictory reading supplies no work at all. -/
#guard (resumed (-1)).any fun work =>
  Interactive.finished work && work.done.map (·.body) == [.value (-1)]
#guard (resumed 5).isNone

/-- A finite example with a modeled result on one branch and a gap on the other. -/
def split : Program Integers Nat :=
  .ask false fun x => if x = 0 then .ret 0 else .gap "nonzero"

/-- Restrict both the gap and the terminal witness using the same domain. -/
def reconsider (x : Int) : Option (List (End Nat)) :=
  let ws : List (World Integers) := [fun _ => 0, fun _ => 1]
  let update := Search.restrict split [] (some ⟨false,x⟩) (restrictFinite ws)
  update.restart?.map fun ready => (advance (fromEvidence (I := Integers)) 2 ready).done.map (·.body)

/-! {name}`restrictFinite` must distinguish the successful branch, the surviving
gap and the reading outside the declared domain. -/
#guard reconsider 0 = some [.value 0]
#guard reconsider 1 = some [.gap "nonzero"]
#guard reconsider 2 = none

end EvidenceChecks
