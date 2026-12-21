module

public import Belay.Sqlite.Model.Bags.ND

public section

set_option doc.verso true

/-!
# Certain results and inclusion of result sets

A computation is certain when it permits exactly one result. One result set is included in
another when the second permits each result of the first. {lit}`bind` keeps inclusion, so a step
that permits fewer results gives a composition that permits fewer results. The sample lemmas
build one permitted result of a composition from one result of each step.
-/

namespace Belay.Sqlite.Model.Bags

namespace ND
variable {α β : Type}

/-- {lit}`m` is certain: it is {lit}`pure a` for a result {lit}`a`, so it permits exactly one
result. For example, {lit}`pure 1` is certain. -/
@[expose] def Certain (m : ND α) : Prop := ∃ a, m = pure a

/-- Inclusion of result sets: {lit}`m₁ ≤ m₂` when {lit}`m₂` permits each result that {lit}`m₁`
permits. -/
instance : LE (ND α) := ⟨fun m₁ m₂ => ∀ a, m₁ a → m₂ a⟩

end ND

end Belay.Sqlite.Model.Bags
