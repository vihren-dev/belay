import BelayFoundations.Core

set_option doc.verso true

namespace BelayFoundations
namespace Exec
variable {I : Interface}

/-- Typed readings, newest first. Use the empty list before the first observation. -/
abbrev Hist (I : Interface) := List ((q : I.Q) × I.A q)

/-- Every recorded answer equals the world's answer. An empty history allows every world. -/
def Agrees (h : Hist I) (w : World I) : Prop := ∀ e ∈ h, w e.1 = e.2

/-- At least one admissible world agrees with every recorded answer. -/
def Sat (ok : World I → Prop) (h : Hist I) : Prop := ∃ w, ok w ∧ Agrees h w

/-- Agreement after adding a reading requires both the new answer and the old agreement.
Split list membership into the head and tail cases. -/
theorem agrees_cons {h : Hist I} {w : World I} {q : I.Q} {a : I.A q} :
    Agrees (⟨q,a⟩ :: h) w ↔ w q = a ∧ Agrees h w := by simp [Agrees]
end Exec

/-- Describe both internal choices and external facts. Use {lean}`Unit`
for the environment when there are no external facts. -/
structure Contract (W E : Type) where
  /-- The external facts of a world, such as a clock reading. -/
  environment : W → E
  /-- Which external facts the client permits. -/
  allowed : E → Prop
  /-- Which complete assignments the client permits. -/
  valid : W → Prop
  /-- Every valid world projects to an allowed environment. -/
  sound : ∀ w, valid w → allowed (environment w)
  /-- At least one environment is allowed. -/
  inhabited : ∃ e, allowed e
  /-- Every allowed environment has at least one valid world with those facts. -/
  extendsEnv : ∀ e, allowed e → ∃ w, valid w ∧ environment w = e

namespace Contract
variable {W E : Type}

/-- Every contract has a valid world. Extend an allowed environment. -/
theorem hasWorld (c : Contract W E) : ∃ w, c.valid w := by
  obtain ⟨e,he⟩ := c.inhabited
  obtain ⟨w,hw,_⟩ := c.extendsEnv e he
  exact ⟨w,hw⟩

/-- All uncertainty is internal. Supply one admissible assignment to rule out vacuity. -/
def internal (valid : W → Prop) (witness : ∃ w, valid w) : Contract W Unit where
  environment _ := ()
  allowed _ := True
  valid := valid
  sound _ _ := trivial
  inhabited := ⟨(), trivial⟩
  extendsEnv _ _ := witness.elim fun w h => ⟨w,h,rfl⟩

/-- Combine two contracts with separate assignments and external facts. -/
def product {V F : Type} (a : Contract W E) (b : Contract V F) :
    Contract (W × V) (E × F) where
  environment p := (a.environment p.1, b.environment p.2)
  allowed e := a.allowed e.1 ∧ b.allowed e.2
  valid p := a.valid p.1 ∧ b.valid p.2
  sound p h := ⟨a.sound _ h.1, b.sound _ h.2⟩
  inhabited := by
    obtain ⟨x,hx⟩ := a.inhabited
    obtain ⟨y,hy⟩ := b.inhabited
    exact ⟨(x,y),hx,hy⟩
  extendsEnv := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨u,hu,eu⟩ := a.extendsEnv x hx
    obtain ⟨v,hv,ev⟩ := b.extendsEnv y hy
    exact ⟨(u,v),⟨hu,hv⟩,Prod.ext eu ev⟩
end Contract
end BelayFoundations
