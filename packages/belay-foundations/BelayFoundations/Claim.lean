import BelayFoundations.History

set_option doc.verso true

namespace BelayFoundations
namespace Exec
variable {I : Interface} {α : Type}
/-- The derived relation of possible outcomes, over the worlds that the contract admits. -/
def Outcomes (ok : World I → Prop) (p : Program I α) (o : End α) : Prop := ∃ w, ok w ∧ run w p = o

/-- A safety claim. A reachable gap makes it false, so a claim never rests on behavior outside the model. -/
def Always (ok : World I → Prop) (p : Program I α) (post : α → Prop) : Prop :=
  ∀ w, ok w → ∃ a, run w p = .value a ∧ post a

/-- A claim about possibility. A gap is no witness. -/
def Possibly (ok : World I → Prop) (p : Program I α) (post : α → Prop) : Prop :=
  ∃ w, ok w ∧ ∃ a, run w p = .value a ∧ post a

/-- The claims are exactly quantifiers over the relation. -/
theorem always_iff_outcomes {ok : World I → Prop} {p : Program I α} {post : α → Prop} :
    Always ok p post ↔ ∀ o, Outcomes ok p o → ∃ a, o = .value a ∧ post a := by
  constructor
  · rintro h o ⟨w, hw, rfl⟩; exact h w hw
  · intro h w hw; exact h _ ⟨w, hw, rfl⟩
/-- A universal claim under partial knowledge. -/
def Must (ok : World I → Prop) (h : Hist I) (p : Program I α) (post : End α → Prop) : Prop :=
  ∀ w, ok w → Agrees h w → post (run w p)
end Exec
namespace Origins
open Exec
variable {O E R : Type}

variable (c : Contract O E) (out : O → End (Option R))

/-- Claim predicates assume a modeled prior exists. A gap-only prior remains unresolved. -/
def compatible (o : O) := c.valid o ∧ live (out o)
/-- Some valid origin yields a modeled reply satisfying the predicate. -/
def possible (p : R → Prop) := ∃ o r, c.valid o ∧ out o = .value (some r) ∧ p r
/-- Every compatible origin yields a modeled reply satisfying the predicate. -/
def always (p : R → Prop) :=
  ∀ o, compatible c out o → ∃ r, out o = .value (some r) ∧ p r
/-- Each represented external context has a modeled witness. -/
def robust (p : R → Prop) :=
  ∀ o, compatible c out o → ∃ v r, c.valid v ∧ c.environment v = c.environment o ∧
    out v = .value (some r) ∧ p r
/-- Two valid origins with the same external facts give different replies. -/
def varies := ∃ u v x y, c.valid u ∧ c.valid v ∧ c.environment u = c.environment v ∧
  out u = .value (some x) ∧ out v = .value (some y) ∧ x ≠ y
/-- One reply exists and every compatible origin yields it. -/
def unique := ∃ x, possible c out (· = x) ∧ always c out (· = x)

/-- Exclusion needs complete modeled disagreement and no relevant gap. -/
def excluded (p : R → Prop) := always c out (fun r => ¬ p r)

/-- Guard a verdict about a candidate with a modeled survivor of the prior. -/
def conformance {S : Type} (prior : O → End (Option S)) (event : O → S → End R)
    (claim : (O → End (Option R)) → Prop) : Prop :=
  hasState c prior ∧ claim (extend prior event)

end Origins
end BelayFoundations

namespace BelayFoundations
/-- Only a proof of the requested proposition can certify it. An unresolved
request keeps the original type and a reason for the next investigation. -/
inductive Verdict (claim : Prop) where
  /-- Evidence for this exact proposition. -/
  | verified (proof : claim)
  /-- No conclusion has been established. -/
  | unknown (reason : String)

end BelayFoundations
