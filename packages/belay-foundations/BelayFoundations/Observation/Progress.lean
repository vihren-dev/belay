import BelayFoundations.Observation.Tests
import BelayFoundations.Completion

/-!
Finite prefix tests compare prefixes of admitted complete histories.
Closed properties transfer by prefix inclusion. Progress requires a
condition on complete histories.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Completion
variable {X : Type}

/--
A test with depth and proposed history holds when some admitted history
satisfies {name}`Completion.Agree` with the proposed history at every
position from zero through that depth. To test a single frame, use depth
zero. Parts of the proposed history past the depth impose no condition.
-/
def prefixes (runs : (Nat → X) → Prop) (x : Nat × (Nat → X)) :=
  ∃ q, runs q ∧ Agree x.1 x.2 q

/--
Prefix refinement holds exactly when every closed property that holds
for every admitted right history also holds for every admitted left
history. A closed property holds if each finite prefix has an extension
with the property. For the converse use the closed property of having,
at every depth, a compatible prefix from the right histories.
-/
theorem safety_iff (p q : (Nat → X) → Prop) :
    Ref prefixes p q ↔ ∀ good, Closed good →
      (∀ a, q a → good a) → ∀ a, p a → good a := by
  constructor
  · intro ref good closed holds a ha
    apply closed a
    intro n
    obtain ⟨b,hb,e⟩ := ref (n,a) ⟨a,ha,fun _ _ => rfl⟩
    exact ⟨b,holds b hb,e⟩
  · rintro pass ⟨n,t⟩ ⟨a,ha,e⟩
    let approx := fun b => ∀ k, prefixes q (k,b)
    have closed : Closed approx := by
      intro b h k
      obtain ⟨c,hc,bc⟩ := h k
      obtain ⟨d,hd,cd⟩ := hc k
      exact ⟨d,hd,fun i hi => (bc i hi).trans (cd i hi)⟩
    have sound : ∀ b, q b → approx b :=
      fun b hb _ => ⟨b,hb,fun _ _ => rfl⟩
    obtain ⟨b,hb,ab⟩ := pass approx closed sound a ha n
    exact ⟨b,hb,fun i hi => (e i hi).trans (ab i hi)⟩

/--
If the right predicate on histories is closed and the left prefix tests
refine the right prefix tests, then every admitted left history is itself
admitted on the right. Use {name}`safety_iff` with the right predicate
as its own closed property.
-/
theorem complete_of_closed {p q : (Nat → X) → Prop} (hq : Closed q)
    (ref : Ref prefixes p q) : ∀ a, p a → q a :=
  (safety_iff p q).mp ref q hq (fun _ h => h)

/--
Assume at least one history is admitted on the left, each left history is
also admitted on the right, and the right histories satisfy
{name}`Completion.MustReturn`. Then the left histories satisfy
{name}`Completion.MustReturn`. Use the given left witness for existence
and apply the right return condition to each admitted left history.
-/
theorem must {A S : Type} {p q : (Nat → Frame A S) → Prop}
    (live : ∃ t, p t) (sub : ∀ a, p a → q a) (hq : MustReturn q) :
    MustReturn p :=
  ⟨live,fun a h => hq.2 a (sub a h)⟩

end BelayFoundations.Obs
