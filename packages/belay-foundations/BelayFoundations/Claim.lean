import BelayFoundations.History

set_option doc.verso true

/-! State what follows from the compatible origins of a history. Distinguish
possibility in one world from possibility in every external context. -/

namespace BelayFoundations
namespace Exec
variable {I : Interface} {α : Type}
/-- The derived relation of possible outcomes, over the worlds that the contract admits. -/
def Outcomes (ok : World I → Prop) (p : Program I α) (o : End α) : Prop := ∃ w, ok w ∧ run w p = o

/-- Every admissible world returns a modeled value satisfying the postcondition.
This holds vacuously when there are no admissible worlds. -/
def Always (ok : World I → Prop) (p : Program I α) (post : α → Prop) : Prop :=
  ∀ w, ok w → ∃ a, run w p = .value a ∧ post a

/-- Some admissible world returns a modeled value satisfying the postcondition. -/
def Possibly (ok : World I → Prop) (p : Program I α) (post : α → Prop) : Prop :=
  ∃ w, ok w ∧ ∃ a, run w p = .value a ∧ post a

/-- Universal safety holds exactly when every admitted outcome is a value
satisfying the postcondition. Unpack or supply the world witnessing the outcome. -/
theorem always_iff_outcomes {ok : World I → Prop} {p : Program I α} {post : α → Prop} :
    Always ok p post ↔ ∀ o, Outcomes ok p o → ∃ a, o = .value a ∧ post a := by
  constructor
  · rintro h o ⟨w, hw, rfl⟩; exact h w hw
  · intro h w hw; exact h _ ⟨w, hw, rfl⟩
/-- Every admissible world agreeing with all recorded answers has an outcome
satisfying the postcondition. This holds vacuously if no world qualifies. -/
def Must (ok : World I → Prop) (h : Hist I) (p : Program I α) (post : End α → Prop) : Prop :=
  ∀ w, ok w → Agrees h w → post (run w p)
end Exec
namespace Origins
open Exec
variable {O E R : Type}

variable (c : Contract O E) (out : O → End (Option R))

/-- The origin is valid and produces either a modeled reply or a gap. -/
def compatible (o : O) := c.valid o ∧ live (out o)
/-- Some valid origin yields a modeled reply satisfying the predicate. -/
def possible (p : R → Prop) := ∃ o r, c.valid o ∧ out o = .value (some r) ∧ p r
/-- Every compatible origin yields a modeled reply satisfying the predicate.
This holds vacuously without compatible origins. Use conformance to guard the prior. -/
def always (p : R → Prop) :=
  ∀ o, compatible c out o → ∃ r, out o = .value (some r) ∧ p r
/-- Every represented context has a modeled reply satisfying the predicate.
This holds vacuously without compatible origins. Use conformance to guard the prior. -/
def robust (p : R → Prop) :=
  ∀ o, compatible c out o → ∃ v r, c.valid v ∧ c.environment v = c.environment o ∧
    out v = .value (some r) ∧ p r
/-- There exist two valid origins with equal external facts whose modeled
replies are inequivalent under the supplied equivalence. -/
def variesBy (same : R → R → Prop) (_ : Equivalence same) :=
  ∃ u v x y, c.valid u ∧ c.valid v ∧ c.environment u = c.environment v ∧
    out u = .value (some x) ∧ out v = .value (some y) ∧ ¬ same x y

/-- Two valid origins with the same external facts give structurally different replies. -/
def varies := variesBy c out Eq ⟨Eq.refl, Eq.symm, Eq.trans⟩

/-- For the given equivalence, some reply meets both conditions.

* By {name}`possible`, some valid origin yields that modeled reply.
* By {name}`always`, every compatible origin yields a modeled reply
  equivalent to it. A compatible gap rules this out. -/
def uniqueBy (same : R → R → Prop) (_ : Equivalence same) :=
  ∃ x, possible c out (· = x) ∧ always c out (fun y => same y x)

/-- One reply exists and every compatible origin yields that exact reply. -/
def unique := uniqueBy c out Eq ⟨Eq.refl, Eq.symm, Eq.trans⟩

/-- Both conditions must hold.

* The prior satisfies {name}`hasState`. Some valid origin has a modeled
  state after the observed prefix.
* The supplied claim holds for the results of {name}`extend` applied to
  the prior and the candidate event. -/
def conformance {S : Type} (prior : O → End (Option S)) (event : O → S → End R)
    (claim : (O → End (Option R)) → Prop) : Prop :=
  hasState c prior ∧ claim (extend prior event)

/-- Exclusion requires both conditions of {name}`conformance`.

* Some valid origin has a modeled state in the prior.
* After {name}`extend` applies the event, every {name}`compatible` origin
  yields a modeled reply that fails the predicate. A compatible gap
  rules out exclusion. Incompatible origins impose no reply condition. -/
def excluded {S : Type} (prior : O → End (Option S)) (event : O → S → End R)
    (p : R → Prop) := conformance c prior event (fun results => always c results (fun r => ¬ p r))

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
