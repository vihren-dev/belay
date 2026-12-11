module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.ND
import Belay.Sqlite.Model.Bags.Append

public section

set_option doc.verso true

/-!
# Bags of bags and one choice for each row

{lit}`Bag.flatMap` joins the bags that a function gives for the rows of a bag, as a join does.
{lit}`Bag.traverse` makes one independent choice for each row of a bag, for example one row of
each group. A list function gives the same choices in list order ({name}`List.mapM`), and
{lit}`traverse_ofList` connects the two.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- For each function {lit}`f` and all lists {lit}`l` and {lit}`m`: if {lit}`m` is a permutation of
{lit}`l`, then the unions of the bags that {lit}`f` gives for the rows of {lit}`l` and of {lit}`m`
are equal.
Proof sketch: induction on the permutation; a swap of two rows swaps two parts of a union, and
UNION ALL is associative and commutative. -/
private theorem union_perm (f : α → Bag β) {l m : List α} (p : l.Perm m) :
    (l.map f).foldr (· ++ ·) (ofList []) = (m.map f).foldr (· ++ ·) (ofList []) := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← append_assoc, append_comm (f y), append_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The union of the bags that {lit}`f` gives for the rows of a bag: a join that pairs each row
with the rows of another source. For example, {lit}`fun a => ofList [a, a]` maps the bag of
{lit}`[1, 2]` to the bag of {lit}`[1, 1, 2, 2]`. -/
def flatMap (f : α → Bag β) : Bag α → Bag β :=
  Quotient.lift (fun l => (l.map f).foldr (· ++ ·) (ofList [])) fun _ _ p => union_perm f p

/-- One independent choice for each row: {lit}`traverse f b` permits each bag of the results that
{lit}`f` permits for the rows of {lit}`b`, one result for each row. It is a bag of pairs (row,
result) whose rows are the rows of {lit}`b`, each pair permitted by {lit}`f`, and whose results are
the permitted bag. For example, with {lit}`f a` permitting {lit}`a` and {lit}`a + 10`, the bag of
{lit}`[1, 2]` permits the bags of {lit}`[1, 2]`, {lit}`[11, 2]`, {lit}`[1, 12]` and {lit}`[11, 12]`.
-/
def traverse (f : α → ND β) (b : Bag α) : ND (Bag β) := fun out =>
  ∃ pairs : Bag (α × β), pairs.map Prod.fst = b ∧ pairs.map Prod.snd = out ∧
    ∀ p ∈ pairs, f p.1 p.2

end Bag

end Belay.Sqlite.Model.Bags
