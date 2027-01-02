import FoundationTests.Contract
import BelayFoundations.Claim

set_option doc.verso true

/-! Check the claims in {lit}`BelayFoundations.Claim` on a clock and
an independent choice. A witness for one reading need not work at every
clock, and contradictory evidence must block exclusion. -/

namespace ClockClient
open BelayFoundations Exec Origins

/-- The prior admits both clocks. -/
def prior (_ : Nat) : End (Option Unit) := .value (some ())

/-- The first program reveals the clock. -/
def direct := extend prior (fun n _ => .value n)

/-- The second reveals an independent internal choice. -/
def internal (w : Nat × Nat) : End (Option Nat) := .value (some w.2)

/-- The control always returns ten. -/
def constant := extend prior (fun _ _ => .value 10)

/-- Ten is {name}`possible`. Eleven rules out both {name}`robust`
and {name}`always` for ten. The clock fixes each reply, so {name}`varies`
is false. -/
example : possible clock direct (· = 10) ∧ ¬ robust clock direct (· = 10) ∧
    ¬ varies clock direct ∧ ¬ always clock direct (· = 10) := by
  refine ⟨⟨10,10,.inl rfl,rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨v,_,_,e,eq,rfl⟩ := h 11 ⟨.inr rfl,trivial⟩
    change v = 11 at e
    subst v
    contradiction
  · rintro ⟨u,v,x,y,_,_,eq,hx,hy,ne⟩
    simp [direct, extend, prior] at hx hy
    exact ne (hx.symm.trans (eq.trans hy))
  · intro h
    obtain ⟨_,eq,rfl⟩ := h 11 ⟨.inr rfl,trivial⟩
    contradiction

/-- The internal choice makes ten {name}`possible` and {name}`robust`.
Changing only that choice witnesses {name}`varies` and refutes
{name}`always` for ten. -/
example : possible choice internal (· = 10) ∧ robust choice internal (· = 10) ∧
    varies choice internal ∧ ¬ always choice internal (· = 10) := by
  refine ⟨⟨(10,10),10,⟨.inl rfl,.inl rfl⟩,rfl,rfl⟩,
    fun w h => ⟨(w.1,10),10,⟨h.1.1,.inl rfl⟩,rfl,rfl,rfl⟩,
    ⟨(10,10),(10,11),10,11,⟨.inl rfl,.inl rfl⟩,⟨.inl rfl,.inr rfl⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  intro h
  obtain ⟨_,eq,rfl⟩ := h (10,11) ⟨⟨.inl rfl,.inr rfl⟩,trivial⟩
  contradiction

/-- For {name}`constant`, ten satisfies {name}`possible`, {name}`robust`
and {name}`always` at both clocks. This rules out {name}`varies`
and supplies the witness for {name}`unique`. -/
example : possible clock constant (· = 10) ∧ robust clock constant (· = 10) ∧
    ¬ varies clock constant ∧ always clock constant (· = 10) ∧ unique clock constant := by
  have p : possible clock constant (· = 10) := ⟨10,10,.inl rfl,rfl,rfl⟩
  have a : always clock constant (· = 10) := fun _ _ => ⟨10,rfl,rfl⟩
  refine ⟨p,fun w h => ⟨w,10,h.1,rfl,rfl,rfl⟩,?_,a,10,p,a⟩
  rintro ⟨_,_,_,_,_,_,_,hx,hy,ne⟩
  simp [constant,extend,prior] at hx hy
  exact ne (hx.symm.trans hy)

/-- Check {name}`excluded` with a surviving prior. The clock is known
to be eleven, which rules out ten. -/
example : excluded clock (restrict (· == 11) prior) (fun n _ => .value n)
    (· = 10) := by
  refine ⟨⟨11,(),.inr rfl,rfl⟩,?_⟩
  rintro n ⟨(rfl|rfl),h⟩
  · contradiction
  · exact ⟨11,rfl,by decide⟩

/-- Check {name}`inconsistent` when two applications of {name}`restrict`
require conflicting readings of the same clock. -/
example : inconsistent clock (restrict (· == 10) (restrict (· == 11) prior)) := by
  rintro n (rfl|rfl) <;> rfl

/-- Check {name}`extend` through {name}`direct`. Equal states in
{name}`prior` can lead to different replies at distinct origins. -/
example : prior 10 = prior 11 ∧ direct 10 ≠ direct 11 := ⟨rfl, by decide⟩

/-- Check that {name}`excluded` fails for every predicate when
no origin supplies a modeled prior state. -/
example (p : Nat → Prop) :
    ¬ excluded clock (fun _ => .value (none : Option Unit)) (fun n _ => .value n) p := by
  rintro ⟨⟨_,_,_,h⟩,_⟩
  cases h

/-- Check that {name}`variesBy` fails when every reply belongs to
the same visible class, even with an independent internal choice. -/
example : ¬ variesBy choice internal (fun _ _ => True)
    ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩ := by
  rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
  exact h trivial
end ClockClient
