import BelayFoundations.Replay

set_option doc.verso true

/-! Check incremental replay against fresh batch execution for two starting
balances in one world. Converging states must preserve their origins and
a later reset cannot erase a gap in an earlier event. -/

namespace ReplayClient
open BelayFoundations Exec Origins Interactive Search

/-- Fix one world, but start it at both possible balances. -/
abbrev I : Interface := ⟨Unit, fun _ => Bool⟩
/-- The sole admitted assignment. -/
def w : World I := fun _ => false
/-- Declare a singleton domain. -/
def base := Contract.internal (fun v => v = w) ⟨w,rfl⟩
/-- Initial balances are external facts. -/
def starts : Starts base Bool Bool where
  admits v _ := v = w
  external _ s := s
  allowed _ _ := True
  worlds _ := ⟨fun ⟨_,h⟩ => h, fun h => ⟨true,h⟩⟩
  sound _ _ _ := trivial
  covers _ s _ := ⟨w,s,rfl,rfl,rfl⟩

/-- Both origins must remain represented, including after resetting. -/
def domain : Domain starts where
  entries := [(w,false),(w,true)]
  covers v s := by cases s <;> simp [starts]

/-- Reset both starts or reach a gap only from the second. -/
def event (reset s : Bool) : Program I (Option Bool) :=
  if reset then .ret (some false) else if s then .gap "earlier" else .ret (some s)

/-- Compare {name}`Domain.runEach` using {name}`Search.fromEvidence` to fresh
{name}`Interactive.batch` execution. Inspect {name}`Interactive.paths` to include
unfinished work even with a zero budget. -/
def compareBatch (events : List (Bool × Nat)) :=
  (domain.runEach fromEvidence event events).all fun (origin,work) =>
    let expected := run origin.1 (batch event (.ret (some origin.2)) (events.map Prod.fst))
    (paths work).map (fun p => run origin.1 p.body) == [expected]

/-! {name}`compareBatch` must agree at the empty prefix and before and after
reset, even without advancement. {name}`Domain.runEach` must retain the
earlier gap for the second origin after both events complete. -/
#guard compareBatch [] && compareBatch [(true,0)] && compareBatch [(true,1)]
#guard compareBatch [(false,0),(true,0)] && compareBatch [(false,1),(true,1)]
#guard (domain.runEach fromEvidence event [(false,1),(true,1)]).map
  (fun (_,work) => work.done.map (·.body)) == [[.value (some false)],[.gap "earlier"]]
end ReplayClient
