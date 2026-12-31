import BelayFoundations.Spec

set_option doc.verso true

/-! One application tree, multiple meanings. Keep using {name}`BelayFoundations.Exec.run`
when a concrete world can answer every reached request directly. -/

namespace BelayFoundations.Exec
variable {I J O : Interface} {A B : Type} {M : Type → Type} [Monad M]

/-- Supply meanings for gaps and typed operations. For example, answer a request
by querying a service or by specifying its allowed replies. A handler need not
supply a total world of answers. -/
structure Handler (O : Interface) (M : Type → Type) where
  /-- Stop at a missing rule, preserving its diagnostic in the standard handlers. -/
  gap : {X : Type} → String → M X
  /-- Handle a single request. The answer type follows from the request. -/
  answer : (q : O.Q) → M (O.A q)

/-- Interpret only the operations of the application. A handler controls how
many continuations are used. Use {name}`run` for direct execution. -/
def interpret (h : Handler O M) : Program O A → M A
  | .ret a => pure a
  | .gap why => h.gap why
  | .ask q k => h.answer q >>= fun a => interpret h (k a)

/-- When every gap bypasses every continuation in a lawful target monad,
interpreting a sequence agrees with sequencing the two interpretations.
Induct over requests and reassociate the target binds. -/
theorem interpret_bind [LawfulMonad M] (h : Handler O M)
    (stop : ∀ {X Y : Type} (s : String) (k : X → M Y), (h.gap s >>= k) = h.gap s)
    (p : Program O A) (f : A → Program O B) :
    interpret h (p.bind f) = (interpret h p >>= fun a => interpret h (f a)) := by
  induction p with
  | ret a => simp [interpret, Program.bind]
  | gap s => exact (stop s _).symm
  | ask q k ih => simp only [Program.bind, interpret, bind_assoc, ih]

/-- Implement operations by programs over another interface. Use a direct world
when no translation is needed. -/
def impl (f : (q : O.Q) → Program I (O.A q)) : Handler O (Program I) :=
  ⟨fun s => .gap s, f⟩

/-- Interpret operations by their allowed ends. Use {name}`Spec.lift` for
a determined read and {name}`Spec.choose` for a fresh opaque decision. -/
def rules (r : (q : O.Q) → Spec J (O.A q)) : Handler O (Spec J) :=
  ⟨fun s => Spec.lift (.gap s), r⟩

/-- If every operation implementation refines its rule under the same contract,
the implementation of any client refines its specification. Induct over the
client and apply {name}`Spec.Refines.bind` at each operation. -/
theorem interpret_refines (c : Contract (World I) (World J))
    (f : (q : O.Q) → Program I (O.A q)) (r : (q : O.Q) → Spec J (O.A q))
    (ok : ∀ q, Spec.Refines c (f q) (r q)) (p : Program O A) :
    Spec.Refines c (interpret (impl f) p) (interpret (rules r) p) := by
  induction p with
  | ret | gap => exact fun _ _ => rfl
  | ask q k ih =>
    simp only [interpret]
    exact Spec.Refines.bind (ok q) ih

/-- For every implementation and client, using singleton rules gives exactly the
graph of the implemented program. Induct on the client and use {name}`Spec.lift_bind`. -/
theorem graph (f : (q : O.Q) → Program I (O.A q)) (p : Program O A) :
    interpret (rules (O := O) (fun q => Spec.lift (f q))) p = Spec.lift (interpret (impl f) p) := by
  induction p with
  | ret | gap => rfl
  | ask q k ih =>
    simp only [interpret]
    change Spec.bind (Spec.lift (f q)) _ = Spec.lift (Program.bind (f q) _)
    rw [Spec.lift_bind]
    congr 1
    funext a
    exact ih a

/-- If the rules at a public world permit every direct answer of a concrete
world, they also permit the direct run of every client there. Follow the
concrete path and supply each actual answer as the intermediate witness. -/
theorem run_allowed {O I : Interface} {A : Type}
    (w : World O) (u : World I) (r : (q : O.Q) → Spec I (O.A q))
    (ok : ∀ q, r q u (.value (w q))) (p : Program O A) :
    interpret (rules (O := O) r) p u (run w p) := by
  induction p with
  | ret | gap => rfl
  | ask q k ih => exact ⟨_, ok q, ih (w q)⟩

end BelayFoundations.Exec
