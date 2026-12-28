import BelayFoundations.Collection
import BelayFoundations.Choice
import BelayFoundations.Contract

set_option doc.verso true

/-! Connect pure deferred views to saved execution requests. Keeping this bridge
separate lets clients evaluate collections without importing the execution core.
A known observation can skip the request for its index. -/

namespace BelayFoundations.Deferred
open Exec
variable {I : Interface} {X A : Type}

/-- Demand an index only for a pending view. The caller retains the original reference. -/
def demand (d : Deferred X A) (saved : Program I X) : Program I A :=
  match d with
  | .known a => .ret a
  | .pending f => saved.bind fun x => .ret (f x)

/-- For every world where the saved program returns an index, demanding any view
returns its evaluation at that index. Split on the view and use the bind equation. -/
theorem run_demand (w : World I) {saved : Program I X} {x : X}
    (h : run w saved = .value x) (d : Deferred X A) :
    run w (d.demand saved) = .value (d.eval x) := by
  cases d with
  | known => rfl
  | pending => simp only [demand, run_bind, h, eval]; rfl

/-- Constants bypass even a gap in an unused index program. -/
@[simp] theorem demand_known (a : A) (saved : Program I X) :
    (known a).demand saved = .ret a := rfl
/-- At every world a gap in the saved program propagates for every pending view. -/
theorem pending_gap (w : World I) {saved : Program I X} {why : String}
    (h : run w saved = .gap why) (f : X → A) :
    run w ((pending f).demand saved) = .gap why := by
  simp only [demand, run_bind, h]

/-- A saved program returns the specified index at every valid world.
There is no obligation outside the contract. -/
def Coherent {E : Type} (c : Contract (World I) E) (index : World I → X)
    (saved : Program I X) : Prop := ∀ w, c.valid w → run w saved = .value (index w)

/-- For any coherent saved program and any two views, both demands in every valid
world return the corresponding observations at one index. Apply the evaluation
law twice to the same successful run. -/
theorem joint_demand {E B : Type} {c : Contract (World I) E} {index : World I → X}
    {saved : Program I X} (h : Coherent c index saved) (a : Deferred X A) (b : Deferred X B)
    (w : World I) (hw : c.valid w) :
    run w (a.demand saved) = .value (a.eval (index w)) ∧
    run w (b.demand saved) = .value (b.eval (index w)) :=
  ⟨run_demand w (h w hw) a, run_demand w (h w hw) b⟩

/-- For every typed embedding, key and contract, a direct request agrees with
looking up that key's question in the world. -/
theorem request_coherent {E K : Type} (c : Contract (World I) E) (e : Embedding K I) (k : K) :
    Coherent c (fun w => w (e.question k)) (e.request k) := fun _ _ => rfl
end BelayFoundations.Deferred
