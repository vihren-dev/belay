module

public import Belay.Core.Nondeterminism

public section

set_option doc.verso true

/-! A symbolic execution can cover many concrete executions. The two
directions of inclusion give different evidence to the checker. -/

namespace Belay.Core

/-- Interpret a symbolic candidate as the concrete objects it represents.
An inconsistent candidate can denote the empty set. -/
structure Representation (S A : Type) where
  /-- All compatible concrete objects, including any observable outcomes. -/
  γ : S → ND A

namespace Representation

variable {S T U A B C : Type}

/-- Interpret a frontier by taking the union over its candidates. -/
@[expose] def frontier (r : Representation S A) (states : ND S) : ND A :=
  states >>= r.γ

/-- For every symbolic input, every concrete output in the {name}`frontier`
of the symbolic step is a result of running the concrete transition
on some input in that candidate's {name}`γ`. No converse is required. -/
def Sound (r : Representation S A) (t : Representation T B)
    (step : S → ND T) (run : A → ND B) : Prop :=
  ∀ s, t.frontier (step s) ≤ (r.γ s >>= run)

/-- For every symbolic input and every concrete input in its {name}`γ`,
each result of the concrete transition belongs to the {name}`frontier`
of the symbolic step. This allows spurious results. -/
def Covers (r : Representation S A) (t : Representation T B)
    (step : S → ND T) (run : A → ND B) : Prop :=
  ∀ s, (r.γ s >>= run) ≤ t.frontier (step s)

/-- For every symbolic input, the {name}`frontier` of the symbolic step
equals the set of all concrete transition results over the input's
{name}`γ`. This includes the case of an empty input denotation. -/
@[expose] def Exact (r : Representation S A) (t : Representation T B)
    (step : S → ND T) (run : A → ND B) : Prop :=
  ∀ s, t.frontier (step s) = (r.γ s >>= run)

/-- For every candidate and concrete object, the object belongs to the
{name}`frontier` of the restriction precisely when it belongs to the
original {name}`γ` and satisfies the evidence predicate. -/
@[expose] def Restricts (r : Representation S A) (step : S → ND S) (evidence : A → Prop) : Prop :=
  ∀ s a, r.frontier (step s) a ↔ r.γ s a ∧ evidence a

/-- For every symbolic input the proposed answers are exactly the
values of the view on the objects in the input's {name}`γ`. Taking
the identity view specifies complete concretization. -/
def Observes (r : Representation S A) (answers : S → ND B) (view : A → B) : Prop :=
  ∀ s, answers s = view <$> r.γ s

variable {r : Representation S A} {t : Representation T B} {u : Representation U C}
  {f : S → ND T} {g : T → ND U} {p : A → ND B} {q : B → ND C}

/-- An implementation is exact for all inputs precisely when it is
sound and covers every transition. Proof sketch: split equality into
both inclusions and apply antisymmetry pointwise. -/
theorem exact_iff : r.Exact t f p ↔ r.Sound t f p ∧ r.Covers t f p := by
  constructor
  · intro h
    exact ⟨fun s => by rw [h s]; exact ND.le_refl _, fun s => by rw [h s]; exact ND.le_refl _⟩
  · exact fun ⟨hs, hc⟩ s => ND.le_antisymm (hs s) (hc s)

/-- For any two sound steps with matching intermediate representations,
their composition is sound for the concrete composition.
Proof sketch: reassociate the unions and apply monotonicity twice. -/
theorem Sound.bind (first : r.Sound t f p) (second : t.Sound u g q) :
    r.Sound u (fun s => f s >>= g) (fun a => p a >>= q) := by
  intro s
  change ((f s >>= g) >>= u.γ) ≤ _
  rw [bind_assoc]
  refine ND.le_trans (ND.bind_mono (ND.le_refl _) second) ?_
  simpa only [frontier, bind_assoc] using
    (ND.bind_mono (first s) (fun b => ND.le_refl (q b)))

/-- For any two covering steps with matching intermediate representations,
their composition covers the concrete composition.
Proof sketch: apply monotonicity first to the input frontier and then
to every intermediate candidate. -/
theorem Covers.bind (first : r.Covers t f p) (second : t.Covers u g q) :
    r.Covers u (fun s => f s >>= g) (fun a => p a >>= q) := by
  intro s
  change _ ≤ ((f s >>= g) >>= u.γ)
  rw [bind_assoc]
  refine ND.le_trans ?_ (ND.bind_mono (ND.le_refl _) second)
  simpa only [frontier, bind_assoc] using
    (ND.bind_mono (first s) (fun b => ND.le_refl (q b)))

/-- The composition of any two exact steps implements their concrete
composition exactly. Proof sketch: compose both directions separately. -/
theorem Exact.bind (first : r.Exact t f p) (second : t.Exact u g q) :
    r.Exact u (fun s => f s >>= g) (fun a => p a >>= q) :=
  exact_iff.mpr ⟨(exact_iff.mp first).1.bind (exact_iff.mp second).1,
    (exact_iff.mp first).2.bind (exact_iff.mp second).2⟩

/-- For any two exact restrictions on the same representation, their
composition retains exactly the objects satisfying both predicates.
Proof sketch: factor the second restriction through the intermediate
candidate, then use the first restriction in both directions. -/
theorem Restricts.bind {left right : S → ND S} {e₁ e₂ : A → Prop}
    (first : r.Restricts left e₁) (second : r.Restricts right e₂) :
    r.Restricts (fun s => left s >>= right) (fun a => e₁ a ∧ e₂ a) := by
  intro s a
  rw [frontier, bind_assoc, ND.bind_apply]
  constructor
  · rintro ⟨mid, before, after⟩
    obtain ⟨belongs, last⟩ := (second mid a).mp after
    obtain ⟨initial, prior⟩ := (first s a).mp (by
      rw [frontier, ND.bind_apply]
      exact ⟨mid, before, belongs⟩)
    exact ⟨initial, prior, last⟩
  · rintro ⟨initial, prior, last⟩
    have intermediate := (first s a).mpr ⟨initial, prior⟩
    rw [frontier, ND.bind_apply] at intermediate
    obtain ⟨mid, before, belongs⟩ := intermediate
    exact ⟨mid, before, (second mid a).mpr ⟨belongs, last⟩⟩

/-- After any exact restriction and exact observation, an answer is
available on some surviving candidate exactly when a compatible original
object satisfies the evidence and gives that answer. Proof sketch:
eliminate the candidate using the restriction law in each direction. -/
theorem Restricts.observe {step : S → ND S} {e : A → Prop}
    {answers : S → ND B} {view : A → B} (restrict : r.Restricts step e)
    (observe : r.Observes answers view) (s : S) (b : B) :
    (step s >>= answers) b ↔ ∃ a, r.γ s a ∧ e a ∧ b = view a := by
  rw [ND.bind_apply]
  constructor
  · rintro ⟨mid, member, seen⟩
    rw [observe, ND.map_apply] at seen
    obtain ⟨a, belongs, same⟩ := seen
    obtain ⟨initial, evidence⟩ := (restrict s a).mp (by
      rw [frontier, ND.bind_apply]
      exact ⟨mid, member, belongs⟩)
    exact ⟨a, initial, evidence, same⟩
  · rintro ⟨a, initial, evidence, same⟩
    have intermediate := (restrict s a).mpr ⟨initial, evidence⟩
    rw [frontier, ND.bind_apply] at intermediate
    obtain ⟨mid, member, belongs⟩ := intermediate
    refine ⟨mid, member, ?_⟩
    rw [observe, ND.map_apply]
    exact ⟨a, belongs, same⟩

end Representation
end Belay.Core
