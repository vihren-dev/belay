import BelayFoundations.Contract

set_option doc.verso true

/-! Observable results in a fixed public world. A relation can describe an opaque
decision without specifying how to compute or enumerate its possible answers. -/

namespace BelayFoundations.Exec

/-- The permitted ends at each public world. For a fully determined result use
{name}`run` and equality. An empty relation describes inconsistent requirements. -/
def Spec (I : Interface) (A : Type) := World I → End A → Prop

namespace Spec
variable {I J : Interface} {A B C : Type}

/-- Retain exactly one execution, including the reason for a gap. -/
def lift (p : Program I A) : Spec I A := fun w o => run w p = o

/-- Permit every legal value. Bind once to share a decision, for example a
permutation, across multiple uses. Two invocations may choose independently. -/
def choose (legal : A → Prop) : Spec I A :=
  fun _ o => ∃ a, legal a ∧ End.value a = o

/-- Pass a permitted value into the continuation in the same world. Any gap
ends the computation immediately. Use this to hide a local decision after use. -/
def bind (p : Spec I A) (k : A → Spec I B) : Spec I B := fun w o =>
  ∃ x, p w x ∧ match x with
    | .gap why => End.gap why = o
    | .value a => k a w o

instance : Monad (Spec I) where
  pure a := lift (.ret a)
  bind := bind

/-- For every pair of continuations, grouping the binds either way permits
the same ends. Regroup the two witnesses, copying an early gap unchanged. -/
theorem bind_assoc (p : Spec J A) (f : A → Spec J B) (g : B → Spec J C) :
    Spec.bind (Spec.bind p f) g = Spec.bind p (fun a => Spec.bind (f a) g) := by
  funext w o
  apply propext
  constructor
  · rintro ⟨mid, ⟨x, hx, h⟩, last⟩
    refine ⟨x, hx, ?_⟩
    cases x with
    | value a => exact ⟨mid,h,last⟩
    | gap tag =>
      change End.gap tag = mid at h
      subst mid
      exact last
  · rintro ⟨x,hx,h⟩
    cases x with
    | value a =>
      obtain ⟨mid,hy,last⟩ := h
      exact ⟨mid,⟨_,hx,hy⟩,last⟩
    | gap tag => exact ⟨.gap tag,⟨_,hx,rfl⟩,h⟩

/-- For any relation, returning the intermediate value preserves every end.
Reduce both kinds of intermediate end to equality. -/
theorem bind_ret (p : Spec I A) : p.bind (fun a => lift (.ret a)) = p := by
  funext w o
  have terminal (x : End A) :
      (match x with
      | .gap s => End.gap s = o
      | .value a => lift (.ret a) w o) ↔ x = o := by cases x <;> rfl
  simp only [bind, terminal, exists_eq_right]

/-- Passing a fixed value to any continuation permits exactly its ends at
that value. Eliminate the unique intermediate witness. -/
theorem ret_bind (a : A) (k : A → Spec I B) : (lift (.ret a)).bind k = k a := by
  funext w o
  simp [bind, lift, run]

instance : LawfulMonad (Spec I) :=
  LawfulMonad.mk' _ (id_map := bind_ret) (pure_bind := ret_bind) (bind_assoc := bind_assoc)

/-- Embedding any sequence agrees with sequencing the embeddings. Expand
{name}`run_bind` and split on the first end, including a possible gap. -/
theorem lift_bind (p : Program I A) (k : A → Program I B) :
    lift (p.bind k) = (lift p).bind (fun a => lift (k a)) := by
  funext w o
  simp [lift, bind, run_bind]
  cases run w p <;> rfl

/-- For any world and end, a hidden choice followed by a continuation permits
that end exactly when some legal witness permits it throughout the continuation.
Introduce or eliminate the intermediate value. -/
theorem choose_bind (legal : A → Prop) (k : A → Spec I B) (w : World I) (o : End B) :
    (choose legal).bind k w o ↔ ∃ a, legal a ∧ k a w o := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, h⟩

/-- At this world some permitted end passes the test. For example, test for
a particular gap. Empty support makes this false. -/
def May (p : Spec I A) (w : World I) (test : End A → Prop) : Prop :=
  ∃ o, p w o ∧ test o

/-- At least one end is possible here and every permitted end passes the test.
To require a modeled answer, make the test reject all gaps. -/
def Must (p : Spec I A) (w : World I) (test : End A → Prop) : Prop :=
  (∃ o, p w o) ∧ ∀ o, p w o → test o

/-- At a public world, admit exactly the runs of valid concrete worlds
projecting there. This includes gaps and leaves disallowed worlds empty. -/
def project (c : Contract (World I) (World J)) (p : Program I A) : Spec J A :=
  fun u o => ∃ w, c.valid w ∧ c.environment w = u ∧ run w p = o

/-- Every valid concrete world gives a permitted end at its projection.
Invalid worlds impose no duty. Extra permitted ends need no witness. -/
def Refines (c : Contract (World I) (World J)) (p : Program I A) (m : Spec J A) : Prop :=
  ∀ w, c.valid w → m (c.environment w) (run w p)

/-- Every end permitted at an allowed world has a valid concrete witness.
No witness is required for a disallowed world. -/
def Covers (c : Contract (World I) (World J)) (p : Program I A) (m : Spec J A) : Prop :=
  ∀ u, c.allowed u → ∀ o, m u o → project c p u o

variable {c : Contract (World I) (World J)} {p : Program I A} {m : Spec J A}

/-- Soundness and coverage together mean agreement on all allowed worlds.
Use the contract's soundness to specialize the reverse implication. -/
theorem exact_iff : Refines c p m ∧ Covers c p m ↔
    ∀ u, c.allowed u → ∀ o, project c p u o ↔ m u o := by
  constructor
  · rintro ⟨sound, cover⟩ u hu o
    refine ⟨?_, cover u hu o⟩
    rintro ⟨w, hw, rfl, rfl⟩
    exact sound w hw
  · intro h
    exact ⟨fun w hw => (h _ (c.sound w hw) _).mp ⟨w, hw, rfl, rfl⟩,
      fun u hu o => (h u hu o).mpr⟩

/-- An implementation gives at least one permitted end at every allowed world.
Extend that world to a valid assignment and apply refinement. -/
theorem Refines.inhabited {p : Program I A} {m : Spec J A} (h : Refines c p m)
    (u : World J) (hu : c.allowed u) : ∃ o, m u o := by
  obtain ⟨w, hw, rfl⟩ := c.extendsEnv u hu
  exact ⟨_, h w hw⟩

/-- If the first program and every continuation refine their specifications
under the same contract, so does their sequence. Use the actual first result
as the witness and propagate its gap unchanged. -/
theorem Refines.bind {p : Program I A} {m : Spec J A}
    {f : A → Program I B} {k : A → Spec J B}
    (h : Refines c p m) (hk : ∀ a, Refines c (f a) (k a)) :
    Refines c (p.bind f) (m.bind k) := by
  intro w hw
  refine ⟨_, h w hw, ?_⟩
  rw [run_bind]
  cases run w p with
  | gap => rfl
  | value a => exact hk a w hw

/-- Any required property of the specification holds on every valid run of
a refining program. Apply the universal part at the projected world. -/
theorem Refines.must (h : Refines c p m) {test : End A → Prop} {w : World I}
    (hw : c.valid w) (all : Must m (c.environment w) test) : test (run w p) :=
  all.2 _ (h w hw)

end Spec
end BelayFoundations.Exec
