module

public section

set_option doc.verso true

namespace Belay

/-!
# Nondeterministic results

{lit}`ND α` describes a set of results by a predicate on {lit}`α`. The monad composes
computations. A later step can depend on the result of an earlier step.
-/

/-- The results that a computation may give. For example, {lit}`fun n => n = 1 ∨ n = 2`
permits two natural numbers. -/
@[expose] def ND (α : Type) : Type := α → Prop

/-- The monad of result sets. {lit}`pure a` permits only {lit}`a`. {lit}`m >>= f` permits each result of
{lit}`f a`, for each result {lit}`a` that {lit}`m` permits. -/
instance : Monad ND where
  pure a := fun b => b = a
  bind m f := fun b => ∃ a, m a ∧ f a b

/-!
# Certain results and inclusion of result sets

A computation is certain when it permits exactly one result. One result set is included in
another when the second permits each result of the first. {lit}`bind` keeps inclusion, so a step
that permits fewer results gives a composition that permits fewer results. The laws in the full
facade build one permitted result of a composition from one result of each step.
-/

namespace ND
variable {α : Type}

/-- {lit}`m` is certain: it is {lit}`pure a` for a result {lit}`a`, so it permits exactly one
result. For example, {lit}`pure 1` is certain. -/
@[expose] def Certain (m : ND α) : Prop := ∃ a, m = pure a

/-- Inclusion of result sets: {lit}`m₁ ≤ m₂` when {lit}`m₂` permits each result that {lit}`m₁`
permits. -/
instance : LE (ND α) := ⟨fun m₁ m₂ => ∀ a, m₁ a → m₂ a⟩

end ND

end Belay
