import BelayFoundations.Claim

set_option doc.verso true

/-! Check {lit}`BelayFoundations.History` on lost replies and resets.
Earlier gaps must survive a new event. Distinct origins must remain
available even when they reach the same state. -/

namespace BelayFoundations.Origins
open BelayFoundations Exec

/-- External Boolean with both environments admitted. -/
def inputs : Contract Bool Bool := ⟨id, fun _ => True, fun _ => True,
  fun _ _ => trivial, ⟨false,trivial⟩, fun b _ => ⟨b,trivial,rfl⟩⟩

/-- Event one lost its reply. The true environment hit a gap. -/
def prior (b : Bool) : End (Option Unit) :=
  if b then .gap "earlier" else .value (some ())

/-- The later reply would reveal the environment if the model reached it. -/
def later := extend prior (fun b _ => .value b)

/-- Test {name}`extend` with an earlier gap. False remains possible, but the
gap defeats universality, robustness and uniqueness. True has no witness,
yet {name}`excluded` cannot certify its absence. -/
theorem earlier_gap :
    possible inputs later (· = false) ∧ ¬ always inputs later (· = false) ∧
    ¬ robust inputs later (· = false) ∧ ¬ unique inputs later ∧
    ¬ possible inputs later (· = true) ∧ ¬ excluded inputs prior (fun b _ => .value b) (· = true) := by
  have bad : ∀ p : Bool → Prop, ¬ always inputs later p := by
    intro p h
    obtain ⟨_,eq,_⟩ := h true ⟨trivial,trivial⟩
    contradiction
  refine ⟨⟨false,false,trivial,rfl,rfl⟩, bad _, ?_, ?_, ?_, fun h => bad _ h.2⟩
  · intro h
    obtain ⟨v,r,_,e,eq,_⟩ := h true ⟨trivial,trivial⟩
    change v = true at e
    subst v
    contradiction
  · rintro ⟨_,_,h⟩
    exact bad _ h
  · rintro ⟨b,_,_,eq,rfl⟩
    cases b <;> contradiction

/-- {name}`restrict` may remove the earlier gap using independent evidence. -/
example : always inputs (restrict (!·) later) (· = false) := by
  intro b h
  cases b
  · exact ⟨false,rfl,rfl⟩
  · exact False.elim h.2

/-- Same gap, but an internal choice instead of an external fact. -/
def internal : Contract Bool Unit := ⟨fun _ => (), fun _ => True, fun _ => True,
  fun _ _ => trivial, ⟨(),trivial⟩, fun _ _ => ⟨false,trivial,rfl⟩⟩

/-- {name}`robust` needs only one witness when the two worlds share a context. -/
example : robust internal later (· = false) :=
  fun _ _ => ⟨false,false,trivial,rfl,rfl,rfl⟩

/-- {name}`Starts.worlds` rejects an initialization that drops the valid true world. -/
theorem no_dropped_world (a : Starts inputs Bool Bool) :
    ¬ (∀ w s, a.admits w s → w = false) := by
  intro h
  obtain ⟨s,hs⟩ := (a.worlds true).mpr trivial
  cases h true s hs

/-- One world, two possible starting balances, modeled as booleans. -/
def one : Contract Unit Unit := ⟨id, fun _ => True, fun _ => True,
  fun _ _ => trivial, ⟨(),trivial⟩, fun _ _ => ⟨(),trivial,rfl⟩⟩

/-- Each balance is a separate external context. -/
def externalBalance : Starts one Bool Bool where
  admits _ _ := True
  external _ s := s
  allowed _ _ := True
  worlds _ := ⟨fun _ => trivial, fun _ => ⟨false,trivial⟩⟩
  sound _ _ _ := trivial
  covers _ s _ := ⟨(),s,trivial,rfl,rfl⟩

/-- Both balances share a single context. -/
def internalBalance : Starts one Bool Unit where
  admits _ _ := True
  external _ _ := ()
  allowed _ _ := True
  worlds _ := ⟨fun _ => trivial, fun _ => ⟨false,trivial⟩⟩
  sound _ _ _ := trivial
  covers _ _ _ := ⟨(),false,trivial,rfl,rfl⟩

/-- Read the original balance even after context projection. -/
def balance (o : Unit × Bool) : End (Option Bool) := .value (some o.2)

/-! {name}`states` and {name}`possible` after {name}`joint` must preserve
both starting balances regardless of external or internal classification. -/
example (s : Bool) : states externalBalance balance () s := ⟨s,trivial,rfl⟩
example (s : Bool) : possible (joint externalBalance) balance (· = s) :=
  ⟨((),s),s,trivial,rfl,rfl⟩
example (s : Bool) : possible (joint internalBalance) balance (· = s) :=
  ⟨((),s),s,trivial,rfl,rfl⟩

/-- External balances defeat {name}`varies` because equal contexts force equal
balances. They also defeat {name}`robust` because one context cannot yield false. -/
theorem external_read : ¬ varies (joint externalBalance) balance ∧
    ¬ robust (joint externalBalance) balance (· = false) := by
  constructor
  · rintro ⟨u,v,x,y,_,_,eq,hx,hy,ne⟩
    have same : u.2 = v.2 := congrArg Prod.snd eq
    simp [balance] at hx hy
    exact ne (hx.symm.trans (same.trans hy))
  · intro h
    obtain ⟨v,r,_,eq,hr,rfl⟩ := h ((),true) ⟨trivial,trivial⟩
    have same : v.2 = true := congrArg Prod.snd eq
    simp [balance,same] at hr

/-- {name}`varies` and {name}`robust` hold because both witnesses share one context. -/
theorem internal_read : varies (joint internalBalance) balance ∧
    robust (joint internalBalance) balance (· = false) :=
  ⟨⟨((),false),((),true),false,true,trivial,trivial,rfl,rfl,rfl,by decide⟩,
   fun _ _ => ⟨((),false),false,trivial,rfl,rfl,rfl⟩⟩
end BelayFoundations.Origins

namespace BelayFoundations.Origins
open BelayFoundations Exec

/-- All worlds could be represented and a declared external balance could still be lost.
{name}`Starts.covers` rejects this independently of world coverage. -/
theorem no_dropped_balance (a : Starts one Bool Bool)
    (allowed : a.allowed () true) (classify : ∀ w s, a.external w s = s) :
    ¬ (∀ w s, a.admits w s → s = false) := by
  intro only
  obtain ⟨w,s,hs,_,eq⟩ := a.covers () true allowed
  rw [classify,only w s hs] at eq
  contradiction

/-- Two origins converge on one current state. Evidence about the original
balance can still eliminate one without eliminating the other. -/
def reset (_ : Unit × Bool) : End (Option Bool) := .value (some false)

/-! After convergence, {name}`states` reports a single balance. The original
identities still let {name}`restrict` select exactly one starting balance. -/
example : states externalBalance reset () false ∧
    ¬ states externalBalance reset () true := by
  refine ⟨⟨true,trivial,rfl⟩, ?_⟩
  rintro ⟨_,_,eq⟩
  simp [reset] at eq

example : restrict Prod.snd reset ((),true) = .value (some false) ∧
    restrict Prod.snd reset ((),false) = .value none := ⟨rfl,rfl⟩

/-- A gap alone satisfies neither {name}`hasState` nor {name}`inconsistent`. -/
example : ¬ hasState inputs (restrict id prior) ∧ ¬ inconsistent inputs (restrict id prior) := by
  constructor
  · rintro ⟨b,_,_,eq⟩
    cases b <;> simp [restrict,prior] at eq
  · intro h
    have := h true trivial
    contradiction

end BelayFoundations.Origins

namespace BelayFoundations.Origins
open Exec

/-- {name}`always` must reject a constant later answer behind an earlier gap. -/
example : ¬ always inputs (extend prior (fun _ _ => .value false)) (· = false) := by
  intro h
  obtain ⟨_,eq,_⟩ := h true ⟨trivial,trivial⟩
  contradiction

/-- {name}`step` must carry forward state after a lost modeled error reply. -/
example : step (fun _ : Unit => .value (some ((0, Except.ok ()) : Nat × Except Unit Unit)))
    (fun _ s => .value (some (s.1 + 1,.error ()))) () =
    .value (some (1,.error ())) := rfl
end BelayFoundations.Origins
