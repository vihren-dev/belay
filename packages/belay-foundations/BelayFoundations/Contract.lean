import BelayFoundations.Core

set_option doc.verso true

/-! Specify the allowed environments and the worlds that realize them. Typed
evidence restricts the worlds that can explain an observation. -/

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

open Exec
variable {I : Interface} {K : Type}

/-- Certify external inputs against one declared contract. The occurrence
type can index different answer types, for example clock ticks and user
commands. Internal decisions need no such certificate. -/
structure External (c : Contract (World I) E) (K : Type) (answer : K → Type) where
  /-- Read the declared occurrence, such as a closing clock slot. -/
  request : (k : K) → Program I (answer k)
  /-- Every occurrence returns an answer in every valid world. Invalid
  worlds have no obligation. -/
  total : ∀ w, c.valid w → ∀ k, ∃ a, run w (request k) = .value a
  /-- In any two valid worlds with the same external context, each
  occurrence has the same result. Distinct contexts may disagree. -/
  coherent : ∀ u v, c.valid u → c.valid v → c.environment u = c.environment v →
    ∀ k, run u (request k) = run v (request k)

/-- Certify a family of direct questions by proving that every pair of valid
worlds sharing a context gives equal answers to each external question.
A question always completes, so only agreement needs a client proof. -/
def External.ofQuestions (c : Contract (World I) E) (q : K → I.Q)
    (agree : ∀ u v, c.valid u → c.valid v → c.environment u = c.environment v →
      ∀ k, u (q k) = v (q k)) :
    External c K (fun k => I.A (q k)) where
  request k := Program.query (q k)
  total w _ k := ⟨w (q k), run_query w _⟩
  coherent u v hu hv same k := by
    rw [run_query, run_query, agree u v hu hv same k]

end Contract
end BelayFoundations
