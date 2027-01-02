import BelayFoundations.Contract

set_option doc.verso true

/-! Track each world together with its initial state. Extending an observed
prefix retains the origin of each successor and any earlier gap. -/

namespace BelayFoundations
open Exec

/-- A modeled successor or gap is live. A definite mismatch is excluded. -/
def live {S : Type} : End (Option S) → Prop
  | .value none => False
  | .value (some _) => True
  | .gap _ => True

namespace Origins
variable {W E S C R O : Type}

/-- Check coverage before applying evidence. C records external facts at initialization. -/
structure Starts (base : Contract W E) (S C : Type) where
  /-- Relation before observing the trace. -/
  admits : W → S → Prop
  /-- External facts of this particular start. -/
  external : W → S → C
  /-- Declared joint domain including any correlations. -/
  allowed : E → C → Prop
  /-- Each valid world has a start and only valid worlds have starts. -/
  worlds : ∀ w, (∃ s, admits w s) ↔ base.valid w
  /-- Every start has a declared context. -/
  sound : ∀ w s, admits w s → allowed (base.environment w) (external w s)
  /-- Every declared context has a representative. -/
  covers : ∀ e c, allowed e c →
    ∃ w s, admits w s ∧ base.environment w = e ∧ external w s = c

variable {base : Contract W E}

/-- Lift the existing contract laws to world/start pairs. No choice of a representative. -/
def joint (a : Starts base S C) : Contract (W × S) (E × C) where
  environment p := (base.environment p.1, a.external p.1 p.2)
  allowed p := a.allowed p.1 p.2
  valid p := a.admits p.1 p.2
  sound p := a.sound p.1 p.2
  inhabited := by
    obtain ⟨e,he⟩ := base.inhabited
    obtain ⟨w,hw,_⟩ := base.extendsEnv e he
    obtain ⟨s,hs⟩ := (a.worlds w).mpr hw
    exact ⟨(base.environment w,a.external w s), a.sound w s hs⟩
  extendsEnv := by
    rintro ⟨e,c⟩ h
    obtain ⟨w,s,hs,rfl,rfl⟩ := a.covers e c h
    exact ⟨(w,s),hs,rfl⟩

/-- For every start relation and environment, {name}`Starts.allowed`
permits some external classification for that environment exactly when
{name}`Contract.allowed` permits the environment. Use the coverage laws
to obtain a start in each direction and apply soundness. -/
theorem projection (a : Starts base S C) (e : E) :
    (∃ c, a.allowed e c) ↔ base.allowed e := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨w,s,hs,rfl,_⟩ := a.covers e c h
    exact base.sound w ((a.worlds w).mp ⟨s,hs⟩)
  · intro h
    obtain ⟨w,hw,rfl⟩ := base.extendsEnv e h
    obtain ⟨s,hs⟩ := (a.worlds w).mpr hw
    exact ⟨_,a.sound w s hs⟩

/-- A state belongs to this world when some admitted start in the world
has that state as its modeled outcome. -/
def states (a : Starts base S C) (out : W × S → End (Option S)) (w : W) (t : S) :=
  ∃ s, a.admits w s ∧ out (w,s) = .value (some t)

/-- Candidate event. An earlier gap propagates and a mismatch stays excluded. -/
def extend (prior : O → End (Option S)) (event : O → S → End R) (o : O) : End (Option R) :=
  match prior o with
  | .gap g => .gap g
  | .value none => .value none
  | .value (some s) => match event o s with
    | .gap g => .gap g
    | .value r => .value (some r)

/-- Only independently established evidence can eliminate a gap. -/
def restrict (ev : O → Bool) (out : O → End (Option S)) (o : O) : End (Option S) :=
  if ev o then out o else .value none

/-- An earlier gap survives every candidate operation by case analysis on the prior. -/
theorem retain_gap (prior : O → End (Option S)) (event : O → S → End R)
    (o : O) (g : String) (h : prior o = .gap g) :
    extend prior event o = .gap g := by simp [extend,h]

/-- Some valid origin has a modeled state after the observed prefix. -/
def hasState {O E S : Type} (c : Contract O E) (prior : O → End (Option S)) :=
  ∃ o s, c.valid o ∧ prior o = .value (some s)
/-- At every valid origin, the prior returns a definite mismatch
({name}`End.value` of {name}`Option.none`). Invalid origins impose no
condition. Without valid origins this would hold vacuously, but
{name}`Contract.hasWorld` guarantees a valid origin. -/
def inconsistent {O E S : Type} (c : Contract O E) (prior : O → End (Option S)) :=
  ∀ o, c.valid o → prior o = .value none

/-- Execute an observed step at each surviving origin. Preserve earlier gaps. -/
def step (prior : O → End (Option S)) (event : O → S → End (Option S)) (o : O) : End (Option S) :=
  match prior o with
  | .gap g => .gap g
  | .value none => .value none
  | .value (some s) => event o s

end Origins
end BelayFoundations
