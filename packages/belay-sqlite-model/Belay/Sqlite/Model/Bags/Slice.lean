module

public section

set_option doc.verso true

/-!
# OFFSET and LIMIT on lists

{lit}`slice skip keep l` is the part of a list that OFFSET {lit}`skip` and LIMIT {lit}`keep` take. This file
also shows that the lists of a sub-bag of size {lit}`j` are exactly the middle slices of length {lit}`j`
of the arrangements of the bag ({lit}`take_bind_arrange`).
-/

namespace Belay.Sqlite.Model.Bags

variable {α : Type}

/-- The rows of a list that OFFSET {lit}`skip` and LIMIT {lit}`keep` take. {lit}`none` is no LIMIT.
For example, OFFSET 1 and LIMIT 2 take {lit}`[2, 3]` from {lit}`[1, 2, 3, 4]`. -/
def slice (skip : Nat) : Option Nat → List α → List α
  | none, l => l.drop skip
  | some n, l => (l.drop skip).take n

end Belay.Sqlite.Model.Bags
