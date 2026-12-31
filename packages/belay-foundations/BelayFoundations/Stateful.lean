import BelayFoundations.Interpret

set_option doc.verso true

/-! A hidden commitment may constrain later requests. Keep its successor state
with the reply until every dependent use is finished. -/

namespace BelayFoundations.Exec
variable {O I J : Interface} {S T A B : Type}

/-- Implement requests with persistent private state. For example, reserve
an address when a fresh value is requested. Use {name}`impl` for stateless reads. -/
def stateImpl (f : (q : O.Q) → StateT S (Program I) (O.A q)) :
    Handler O (StateT S (Program I)) :=
  ⟨fun why _ => .gap why, f⟩

/-- Specify joint replies and successor states. Use {name}`rules` when replies
do not constrain later calls. A gap bypasses the state continuation. -/
def stateRules (r : (q : O.Q) → StateT T (Spec J) (O.A q)) :
    Handler O (StateT T (Spec J)) :=
  ⟨fun why _ => Spec.lift (.gap why), r⟩

/-- At every valid world and related pair of initial states, a concrete gap
requires the identical allowed gap. A value requires an allowed equal value
with some related successor. Invalid worlds and unrelated states impose no duty.
Use equality for the relation when both handlers keep the same state. -/
def Simulates (c : Contract (World I) (World J)) (rel : S → T → Prop)
    (p : StateT S (Program I) A) (m : StateT T (Spec J) A) : Prop :=
  ∀ w, c.valid w → ∀ s t, rel s t →
    match run w (p s) with
    | .gap why => m t (c.environment w) (.gap why)
    | .value (a, s') => ∃ t', rel s' t' ∧ m t (c.environment w) (.value (a,t'))

variable {c : Contract (World I) (World J)} {rel : S → T → Prop}

/-- If the first computations simulate each other in the stated direction
and every pair of continuations does too, the sequences satisfy the same
simulation. Thread the related successors through the second proof, or
propagate the first gap. -/
theorem Simulates.bind {p : StateT S (Program I) A} {m : StateT T (Spec J) A}
    {f : A → StateT S (Program I) B} {k : A → StateT T (Spec J) B}
    (h : Simulates c rel p m) (hk : ∀ a, Simulates c rel (f a) (k a)) :
    Simulates c rel (p >>= f) (m >>= k) := by
  intro w hw s t st
  have first := h w hw s t st
  simp only [StateT.bind, Bind.bind, run_bind]
  cases e : run w (p s) with
  | gap why =>
    rw [e] at first
    exact ⟨.gap why, first, rfl⟩
  | value pair =>
    rcases pair with ⟨a, s'⟩
    rw [e] at first
    obtain ⟨t', related, allowed⟩ := first
    have second := hk a w hw s' t' related
    dsimp only
    cases last : run w (f a s') with
    | gap why =>
      rw [last] at second
      exact ⟨_, allowed, second⟩
    | value ans =>
      rcases ans with ⟨b, s''⟩
      rw [last] at second
      obtain ⟨t'', rel', ok⟩ := second
      exact ⟨t'', rel', _, allowed, ok⟩

/-- If every operation simulates its joint rule, every client simulates the
corresponding stateful interpretation. Induct on the request tree. At a
return reuse the current relation, and at a request use {name}`Simulates.bind`. -/
theorem interpret_simulates
    (f : (q : O.Q) → StateT S (Program I) (O.A q))
    (r : (q : O.Q) → StateT T (Spec J) (O.A q))
    (ok : ∀ q, Simulates c rel (f q) (r q)) (p : Program O A) :
    Simulates c rel (interpret (stateImpl f) p) (interpret (stateRules r) p) := by
  induction p with
  | ret a => exact fun _ _ _ t h => ⟨t, h, rfl⟩
  | gap => exact fun _ _ _ _ _ => rfl
  | ask q k ih => exact Simulates.bind (ok q) ih

/-- Once a simulation holds, discarding the two final states gives ordinary
refinement from any related starts. Split on the concrete end. On a value,
use the joint abstract witness before forgetting its state. -/
theorem Simulates.forget {p : StateT S (Program I) A} {m : StateT T (Spec J) A}
    (h : Simulates c rel p m) {s : S} {t : T} (related : rel s t) :
    Spec.Refines c ((p s).bind fun x => .ret x.1)
      ((m t).bind fun x => Spec.lift (.ret x.1)) := by
  intro w hw
  have allowed := h w hw s t related
  rw [run_bind]
  cases e : run w (p s) with
  | gap why =>
    rw [e] at allowed
    exact ⟨.gap why, allowed, rfl⟩
  | value pair =>
    rcases pair with ⟨a, s'⟩
    rw [e] at allowed
    obtain ⟨t', _, ok⟩ := allowed
    exact ⟨_, ok, rfl⟩

end BelayFoundations.Exec
