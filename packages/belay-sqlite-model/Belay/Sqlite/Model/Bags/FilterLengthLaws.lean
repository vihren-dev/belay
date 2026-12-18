module



public section

set_option doc.verso true

/-! A pairwise exclusion property bounds the number of matches in a list.
The unique key lookup proof uses this bound to rule out two matching rows. -/

namespace Belay.Sqlite.Model

/-- For every list and property: if no two elements of the list, in list order, both have the
property, at most one element of the list has it. Proof sketch: induction on the list; when the
head has the property, no later element has it. -/
theorem filter_length_le_one_of_pairwise {α} {property : α → Bool} :
    ∀ {list : List α}, list.Pairwise (fun a b => ¬(property a = true ∧ property b = true)) →
      (list.filter property).length ≤ 1
  | [], _ => by simp
  | head :: rest, pairwise => by
    rw [List.pairwise_cons] at pairwise
    by_cases holds : property head = true
    · have none : rest.filter property = [] :=
        List.filter_eq_nil_iff.mpr fun other member atOther => pairwise.1 other member ⟨holds, by simpa using atOther⟩
      simp [holds, none]
    · simpa [List.filter_cons, holds] using filter_length_le_one_of_pairwise pairwise.2

end Belay.Sqlite.Model
