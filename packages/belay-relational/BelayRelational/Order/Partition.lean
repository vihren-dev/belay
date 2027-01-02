import BelayRelational.Order
import BelayRelational.Keys
set_option doc.verso true

/-! Restrict a realized order to one key class. This module brings
{name}`Belay.Relational.Keys.fiber` into the ordering interface so that
clients of the basic order module can omit key operations. -/
namespace Belay.Relational.Order
open BelayFoundations
variable {A I : Type} {r : Family I A} {p : BelayFoundations.Order.Strict I}
  {pins : List (BelayFoundations.Order.Pin I)}

/-- Restrict a realized order to a class, keeping precedence. Original position pins are discarded
because indices change. -/
def Layout.partition [DecidableEq K] (o : Layout r p pins) (k : A → K) (c : K) :
    Layout (Keys.fiber k r c) p [] where
  view := Keys.fiber k o.view c
  valid := by
    refine ⟨o.valid.1.filter _,?_⟩
    refine ⟨(Keys.fiber k r c).unique, (o.valid.1.filter _).map Occurrence.key, ?_,
      by simp [BelayFoundations.Order.Pinned]⟩
    have e := List.pairwise_map.mp o.valid.2.2.2.1
    exact List.pairwise_map.mpr (e.filter _)

end Belay.Relational.Order
