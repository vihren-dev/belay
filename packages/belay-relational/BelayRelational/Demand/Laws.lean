import BelayFoundations.Claim
import BelayRelational.Demand

set_option doc.verso true

/-! Pointwise and exact outcome laws. A satisfiable history witnesses
a possible assignment, independently of whether a read was necessary. -/
namespace Belay.Relational.Demand
open BelayFoundations Exec
variable {I : Interface} {X A B C : Type}

/-- For any input and two projections, evaluating the joint observation yields both projections of
that same resolved input. Proof sketch. Reduce evaluation of the mapped pair. -/
@[simp] theorem eval_observe (d : Deferred X A) (f : A → B) (g : A → C) (x : X) :
    (observe d f g).eval x = (f (d.eval x), g (d.eval x)) := by simp [observe]

/-- At any site a known value lowers to an immediate return, with no question. Proof sketch. Reduce
demand on the known constructor. -/
@[simp] theorem lower_known (q : I.Q) (a : A) :
    lower (I := I) q (.known a) = .ret a := rfl

/-- At any site a pending function lowers to one question followed by returning its application to the
answer. Proof sketch. Reduce the query continuation. -/
theorem lower_pending (q : I.Q) (f : I.A q → A) :
    lower (I := I) q (.pending f) = .ask q (fun x => .ret (f x)) := rfl

/-- In every world lowering a view produces its value at that world's answer, even when no question is
needed. Proof sketch. Apply the demand equation to a direct query. -/
@[simp] theorem lower_run (q : I.Q) (d : Deferred (I.A q) A) (w : World I) :
    run w (lower q d) = .value (d.eval (w q)) :=
  Deferred.run_demand w (run_query w q) d

/-- If every possible answer gives one fixed value, replacing the view by its certificate preserves its result in every world. This need not preserve requests. Proof sketch. Use {name}`lower_run` and correctness of certification. -/
theorem lower_certify (q : I.Q) (d : Deferred (I.A q) A) (a : A)
    (h : ∀ x, d.eval x = a) (w : World I) :
    run w (lower q (d.certify a h)) = run w (lower q d) := by
  rw [lower_run, lower_run, Deferred.certify_ok]

/-- Two lowered views agree in every allowed world exactly when they agree on each answer extendible
to such a world. With no allowed worlds both conditions are vacuous. Proof sketch. Extract a world
from a satisfiable singleton history, or build that history from the supplied world. -/
theorem lower_congr (ok : World I → Prop) (q : I.Q) (d e : Deferred (I.A q) A) :
    (∀ w, ok w → run w (lower q d) = run w (lower q e)) ↔
      ∀ x, Sat ok [⟨q,x⟩] → d.eval x = e.eval x := by
  constructor
  · rintro h x ⟨w, hw, agrees⟩
    have eq := h w hw
    rw [lower_run, lower_run, (agrees_cons.mp agrees).1] at eq
    exact End.value.inj eq
  · intro h w hw
    rw [lower_run, lower_run, h (w q) ⟨w,hw,by simp [Agrees]⟩]

/-- An end is possible exactly when some admissible answer evaluates to that value. Even a known
result requires a world satisfying the contract. Proof sketch. Record the world's answer or recover
the world from the history witness. -/
theorem lower_outcomes (ok : World I → Prop) (q : I.Q) (d : Deferred (I.A q) A) (o : End A) :
    Outcomes ok (lower q d) o ↔ ∃ x, Sat ok [⟨q,x⟩] ∧ o = .value (d.eval x) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w q,⟨w,hw,by simp [Agrees]⟩,lower_run q d w⟩
  · rintro ⟨x,⟨w,hw,h⟩,rfl⟩
    exact ⟨w,hw,by rw [lower_run, (agrees_cons.mp h).1]⟩

/-- In any world the joint read returns the two evaluations at their respective answers in that same world. Proof sketch. Expand sequential binding and apply {name}`lower_run` twice. -/
@[simp] theorem pair_run (q : I.Q) (d : Deferred (I.A q) A)
    (r : I.Q) (e : Deferred (I.A r) B) (w : World I) :
    run w (pair q d r e) = .value (d.eval (w q), e.eval (w r)) := by
  simp only [pair, run_bind, lower_run, run_ret]

/-- For two views of one question, combining them before lowering preserves the paired result in every
world. The physical read count can change. Proof sketch. Evaluate both sides and use the simultaneous
evaluation law. -/
theorem fuse (q : I.Q) (d : Deferred (I.A q) A) (e : Deferred (I.A q) B) (w : World I) :
    run w (pair q d q e) = run w (lower q (Deferred.lift₂ Prod.mk d e)) := by simp

/-- A pair is possible exactly when one admissible world realizes both answers and the two evaluations
produce the pair. Repeated sites must agree. Proof sketch. Record both assignments from a world or
unpack the joint history to recover them. -/
theorem pair_outcomes (ok : World I → Prop) (q : I.Q) (d : Deferred (I.A q) A)
    (r : I.Q) (e : Deferred (I.A r) B) (o : End (A × B)) :
    Outcomes ok (pair q d r e) o ↔
      ∃ x y, Sat ok [⟨r,y⟩,⟨q,x⟩] ∧ o = .value (d.eval x,e.eval y) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w q,w r,⟨w,hw,by simp [Agrees]⟩,pair_run q d r e w⟩
  · rintro ⟨x,y,⟨w,hw,h⟩,rfl⟩
    obtain ⟨hr,hq⟩ := agrees_cons.mp h
    exact ⟨w,hw,by rw [pair_run,hr,(agrees_cons.mp hq).1]⟩

/-- If a policy holds exactly for the jointly realizable answers, possible ends are precisely their evaluated pairs. An empty policy permits no result. Proof sketch. Substitute the policy equivalence into {name}`pair_outcomes`. -/
theorem pair_policy (ok : World I → Prop) (q : I.Q) (d : Deferred (I.A q) A)
    (r : I.Q) (e : Deferred (I.A r) B) (allowed : I.A q → I.A r → Prop)
    (exact : ∀ x y, Sat ok [⟨r,y⟩,⟨q,x⟩] ↔ allowed x y) (o : End (A × B)) :
    Outcomes ok (pair q d r e) o ↔
      ∃ x y, allowed x y ∧ o = .value (d.eval x,e.eval y) := by
  simp only [pair_outcomes, exact]

end Belay.Relational.Demand
