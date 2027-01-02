import BelayFoundations.Contract

set_option doc.verso true

/-! Check {lit}`BelayFoundations.Contract` on clock readings.
Every allowed clock must have a witness even when an internal decision
is independent of the clock. -/

namespace ClockClient
open BelayFoundations

/-- The two permitted clock readings. -/
def allowed (e : Nat) := e = 10 ∨ e = 11

/-- A direct reading contains no internal uncertainty. -/
def clock : Contract Nat Nat :=
  ⟨id, allowed, allowed, fun _ h => h, ⟨10,.inl rfl⟩, fun e h => ⟨e,h,rfl⟩⟩

/-- The second coordinate is independent of the clock. -/
def choice : Contract (Nat × Nat) Nat where
  environment := Prod.fst
  allowed := allowed
  valid w := allowed w.1 ∧ allowed w.2
  sound _ h := h.1
  inhabited := clock.inhabited
  extendsEnv e h := ⟨(e,10),⟨h,.inl rfl⟩,rfl⟩

/-- {name}`choice` must admit every allowed combination of clock and internal answer. -/
example (e i : Nat) (he : allowed e) (hi : allowed i) : choice.valid (e,i) := ⟨he,hi⟩

/-- {name}`Contract.extendsEnv` rules out a domain limited to ten when eleven is allowed. -/
example (c : Contract Nat Nat) (h : c.allowed 11)
    (only : ∀ w, c.valid w → c.environment w = 10) : False := by
  obtain ⟨w,hw,eq⟩ := c.extendsEnv 11 h
  exact (by decide : (10 : Nat) ≠ 11) ((only w hw).symm.trans eq)

/-- {name}`Contract.product` must keep the two clock assignments independent. -/
example : (clock.product choice).valid (10,(11,10)) := ⟨.inl rfl,.inr rfl,.inl rfl⟩

/-- {name}`Exec.Sat` rejects conflicting readings of the same clock. -/
example : ¬ Exec.Sat (I := ⟨Unit, fun _ => Nat⟩) (fun _ => True) [⟨(),10⟩,⟨(),11⟩] := by
  rintro ⟨w,_,h⟩
  simp [Exec.Agrees] at h
  exact (by decide : (10 : Nat) ≠ 11) (h.1.symm.trans h.2)
end ClockClient
