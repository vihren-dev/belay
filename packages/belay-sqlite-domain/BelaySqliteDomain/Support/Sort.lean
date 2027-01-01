module

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Bags
variable {α : Type}

/-- Check each adjacent pair with the Boolean relation {lit}`le`. For example, a strict
order rejects two equal neighbors. Use {name}`List.Pairwise` for the full specification. -/
def adjacent (le : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | a :: b :: rest => le a b && adjacent le (b :: rest)

/-- For any transitive relation, the adjacent test succeeds exactly when each earlier
element relates to every later one. Induct on the list and use transitivity to extend
the first comparison to the rest of the list. -/
theorem adjacent_iff_pairwise {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) :
    ∀ l : List α, adjacent le l = true ↔ l.Pairwise (le · ·)
  | [] => by simp [adjacent]
  | [_] => by simp [adjacent]
  | a :: b :: rest => by
    rw [adjacent, Bool.and_eq_true, List.pairwise_cons, adjacent_iff_pairwise trans (b :: rest)]
    refine ⟨fun ⟨ab, tail⟩ => ⟨?_, tail⟩, fun ⟨head, tail⟩ => ⟨head b List.mem_cons_self, tail⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ab
    · exact trans a b x ab ((List.pairwise_cons.mp tail).1 x mem)

/-- Reuse an ordered input, such as a scan in rowid order. Otherwise use
{name}`List.mergeSort`. For a total preorder, the sort preserves the input order of tied items. -/
def sortIfNeeded (le : α → α → Bool) (xs : List α) : List α :=
  if adjacent le xs then xs else xs.mergeSort le

/-- For every transitive comparator and every list, {name}`sortIfNeeded` gives the
merge sort result. Merge sort preserves a list that passes the adjacent test. -/
theorem sortIfNeeded_eq {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) (xs : List α) :
    sortIfNeeded le xs = xs.mergeSort le := by
  unfold sortIfNeeded
  split
  · rename_i h
    exact (List.mergeSort_of_pairwise ((adjacent_iff_pairwise trans xs).mp h)).symm
  · rfl

end Belay.Sqlite.Model.Bags
