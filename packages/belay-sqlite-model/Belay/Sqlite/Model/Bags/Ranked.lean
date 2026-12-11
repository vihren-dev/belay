module

public import Belay.Sqlite.Model.Bags.Arrange
import Belay.Sqlite.Model.Bags.Append
import all Belay.Sqlite.Model.Bags.Arrange

public section

set_option doc.verso true

/-!
# Ranked rows

ORDER BY ranks a bag into tie groups. The groups are in order, and the rows of one group are
a bag: SQLite may produce them in any order. A query without ORDER BY has one group.
-/

namespace Belay.Sqlite.Model.Bags

/-- Rows in the order of ORDER BY: tie groups in order, each a bag. For example,
{lit}`[{1}, {2, 3}]` gives 1 first, then 2 and 3 in either order. -/
abbrev Ranked (α : Type) := List (Bag α)

namespace Ranked
variable {α β : Type}

/-- A bag as one tie group: a query without ORDER BY. -/
def ofBag (b : Bag α) : Ranked α := [b]

/-- The rows without their order: a subquery read as a source. -/
def toBag (r : Ranked α) : Bag α := r.foldr (· ++ ·) (Bag.ofList [])

/-- The rows mapped one by one: a projection after ORDER BY keeps the tie groups. -/
def map (f : α → β) (r : Ranked α) : Ranked β := List.map (Bag.map f) r

/-- The lists in which SQLite may produce the rows: each group in some order, the groups in
their order. -/
def arrange : Ranked α → ND (List α)
  | [] => pure []
  | g :: gs => do
    let l ← g.arrange
    let m ← arrange gs
    pure (l ++ m)

/-- For each list {lit}`l`: the ranking without groups permits {lit}`l` if and only if {lit}`l` is empty.
Proof sketch: by the definition of {name}`Ranked.arrange`. -/
@[simp] theorem arrange_nil_apply (l : List α) : arrange ([] : Ranked α) l ↔ l = [] := by rfl

/-- For each group {lit}`g`, groups {lit}`gs` and list {lit}`l`: {lit}`g :: gs` permits {lit}`l` if and only if {lit}`l` is
an arrangement of {lit}`g` followed by a list that {lit}`gs` permits.
Proof sketch: by the definition of {name}`Ranked.arrange`. -/
@[simp] theorem arrange_cons_apply (g : Bag α) (gs : Ranked α) (l : List α) :
    arrange (g :: gs) l ↔ ∃ l₁, g.arrange l₁ ∧ ∃ l₂, arrange gs l₂ ∧ l = l₁ ++ l₂ := by rfl

end Ranked

end Belay.Sqlite.Model.Bags
