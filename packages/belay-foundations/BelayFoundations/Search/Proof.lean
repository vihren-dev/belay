import BelayFoundations.Search

set_option doc.verso true

/-! Discharge a universal claim by combining search results with proofs for
every residual path. Validate existential witnesses by independent replay
in the declared domain. -/

namespace BelayFoundations.Search
open Exec
variable {I : Interface} {ok : World I → Prop} {A : Type}

/-- For any program, satisfiable initial history, finder, budget and
postcondition, assume every completed outcome satisfies the postcondition.
Assume also that each ready or blocked residual program satisfies it in
every valid world agreeing with that path's history. Then the original
program satisfies the postcondition in every valid world agreeing with
the initial history.

By {name}`initial` and {name}`exact_at`, each such run appears on a ready,
blocked or completed path. Apply the corresponding residual or terminal
hypothesis. -/
theorem finish (f : Finder ok) (p : Program I A) (h : Hist I) (sat : Sat ok h)
    (n : Nat) (post : End A → Prop)
    (closed : ∀ t ∈ (advance f n (start p h sat)).done, post t.body)
    (residual : ∀ t ∈ (advance f n (start p h sat)).todo ++
        (advance f n (start p h sat)).blocked, Must ok t.hist t.body post) :
    Must ok h p post := by
  intro w hw ag
  have rep := (exact_at f _ w hw (run w p) n).mpr ((initial p h sat w _).mpr ⟨ag,rfl⟩)
  rcases rep with ⟨t,mt,agree,e⟩ | ⟨t,mt,agree,e⟩ | ⟨t,mt,_,e⟩
  · rw [← e]; exact residual t (List.mem_append_left _ mt) w hw agree
  · rw [← e]; exact residual t (List.mem_append_right _ mt) w hw agree
  · rw [← e]; exact closed t mt

/-- Check a proposed world against the original domain and observation.
A valid world with a matching value verifies {name}`Possibly`.
A domain mismatch, a failing observation or a gap leaves the claim
open. A gap keeps its original reason. -/
def validate (ok : World I → Prop) [DecidablePred ok] (p : Program I A)
    (post : A → Prop) [DecidablePred post] (w : World I) : Verdict (Possibly ok p post) :=
  if hw : ok w then
    match h : run w p with
    | .gap why => .unknown why
    | .value a =>
      if ha : post a then .verified ⟨w, hw, a, h, ha⟩
      else .unknown "The result fails the observation check. Try another world."
  else .unknown "The world is outside the domain. Supply an admitted world."
end BelayFoundations.Search
