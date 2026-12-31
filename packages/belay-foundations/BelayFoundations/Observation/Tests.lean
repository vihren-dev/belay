import BelayFoundations.Math.Summary

/-!
A view assigns a predicate of possible observations to each program. A test
can include a world, a budget, a scheduler, and an observation. Keep related
observations in one test when their joint occurrence matters.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
variable {P Q X Y : Type}

/--
Every test that holds for the implementation also holds for the specification.
For example, use the same test for two outputs that must occur together. When
no test holds for the implementation, refinement holds for any specification.
-/
def Ref (v : P → X → Prop) (p q : P) := ∀ x, v p x → v q x

/--
The two programs give equal predicates on the selected tests. With terminal
outcomes as the tests, each program has exactly the same possible terminal
outcomes. Use {name}`Ref` when only one direction of inclusion is required.
-/
def Same (v : P → X → Prop) (p q : P) := v p = v q

/--
Two programs have equal test predicates if and only if each refines the other.
The reverse implication uses the two implications at each test to get equality
of the predicates.
-/
theorem same_iff (v : P → X → Prop) (p q : P) :
    Same v p q ↔ Ref v p q ∧ Ref v q p := by
  constructor
  · intro h
    unfold Same at h
    constructor <;> intro x h' <;> simp_all
  · rintro ⟨pq,qp⟩
    exact funext fun x => propext ⟨pq x, qp x⟩

/--
If the first program refines the second and the second refines the third under
the same view, then the first refines the third. Apply the two inclusions in
order at each test that holds for the first program.
-/
theorem trans {v : P → X → Prop} {p q r : P} (a : Ref v p q) (b : Ref v q r) :
    Ref v p r := fun x h => b x (a x h)

/--
Test a program by applying the given function and then testing its result. For
example, the function can append a continuation before a test checks possible
outcomes. Use the original view when the function is the identity.
-/
def pull (f : P → Q) (v : Q → Y → Prop) := fun p => v (f p)

/--
For every pair of programs, refinement under the source view implies refinement
under the target view. For example, a view that records outcomes together
with events can suffice for a target view that records only outcomes. There
is no requirement on pairs that fail the source refinement.
-/
def Enough (v : P → X → Prop) (t : P → Y → Prop) :=
  ∀ p q, Ref v p q → Ref t p q

/--
For every pair of programs, preservation of refinement by the function under
the output view is equivalent to sufficiency of the input view for the pulled
back output view. Both conditions unfold to the same implication.
-/
theorem criterion (v : P → X → Prop) (out : Q → Y → Prop) (f : P → Q) :
    (∀ p q, Ref v p q → Ref out (f p) (f q)) ↔ Enough v (pull f out) := Iff.rfl

/--
Preservation of equality of views by the function is equivalent to existence of
a decoder on {name}`Summary.Image` that agrees with the function's output view
for every encoded program. The decoder only has to accept reachable summaries.
Apply {name}`Summary.factor` to the input view and the pulled back output view.
-/
theorem decode (v : P → X → Prop) (out : Q → Y → Prop) (f : P → Q) :
    (∀ p q, Same v p q → Same out (f p) (f q)) ↔
      ∃ read : Summary.Image v → Y → Prop, ∀ p, read (Summary.encode v p) = out (f p) :=
  Summary.factor v (pull f out)

/--
The source view suffices for the target view exactly when a decoder on reachable
summaries satisfies both conditions:

* For every program, decoding its encoded summary gives its target view.
* For every pair of summaries, inclusion of the represented source tests
  implies inclusion of the decoded target tests.

Use {name}`same_iff` and {name}`Summary.factor` to construct the decoder.
Representatives of the reachable summaries establish its monotonicity.
The converse compares the encoded summaries of the two programs.
-/
theorem monotone_decode (v : P → X → Prop) (t : P → Y → Prop) :
    Enough v t ↔ ∃ read : Summary.Image v → Y → Prop,
      (∀ p, read (Summary.encode v p) = t p) ∧
      (∀ a b, (∀ x, a.val x → b.val x) → Ref read a b) := by
  constructor
  · intro h
    have eq : Summary.Enough v t := by
      intro p q hp
      obtain ⟨pq,qp⟩ := (same_iff v p q).mp hp
      exact (same_iff t p q).mpr ⟨h p q pq,h q p qp⟩
    obtain ⟨read,ok⟩ := (Summary.factor v t).mp eq
    refine ⟨read,ok,?_⟩
    rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩ sub
    change Ref read (Summary.encode v p) (Summary.encode v q)
    unfold Ref
    rw [ok,ok]
    exact h p q sub
  · rintro ⟨read,ok,mono⟩ p q sub
    unfold Ref
    rw [← ok p, ← ok q]
    exact mono _ _ sub

/--
For every allowed program transformation, the transformed implementation
refines the transformed specification. For example, a transformation can run
a continuation after the program. If there are no allowed transformations,
every pair satisfies the relation.
-/
def contextual (C : (P → P) → Prop) (v : P → X → Prop) (p q : P) :=
  ∀ f, C f → Ref v (f p) (f q)

/--
Assume the allowed transformations include the identity and are closed under
composition. Then:

* Every pair in {name}`contextual` satisfies refinement in the original view.
* Every allowed transformation preserves {name}`contextual`.
* Every relation that implies refinement and is preserved by each allowed
  transformation implies {name}`contextual` for every pair it relates.

The first assertion tests the identity. The second composes the two
transformations. The third applies stability before checking refinement.
-/
theorem greatest (C : (P → P) → Prop) (v : P → X → Prop) (unit : C id)
    (comp : ∀ f g, C f → C g → C (f ∘ g)) :
    (∀ p q, contextual C v p q → Ref v p q) ∧
    (∀ f, C f → ∀ p q, contextual C v p q → contextual C v (f p) (f q)) ∧
    ∀ R : P → P → Prop, (∀ p q, R p q → Ref v p q) →
      (∀ f, C f → ∀ p q, R p q → R (f p) (f q)) →
      ∀ p q, R p q → contextual C v p q :=
  ⟨fun _ _ h => h id unit, fun f hf _ _ h g hg => h _ (comp g f hg hf),
   fun _ preserve stable p q h f hf => preserve _ _ (stable f hf p q h)⟩

/--
If the implementation refines the specification and every test that the
specification satisfies is safe, then every test the implementation satisfies
is safe. The claim is vacuous for an implementation with no satisfied tests.
Apply the safety law to the same test after transporting it by refinement.
-/
theorem safety {v : P → X → Prop} {p q : P} (h : Ref v p q) {safe : X → Prop}
    (law : ∀ x, v q x → safe x) : ∀ x, v p x → safe x :=
  fun x hx => law x (h x hx)

end BelayFoundations.Obs
