import Belay.Sqlite.Model.Programs.Claims.OutputPermits
import Belay.Sqlite.Model.Bags.Equivalence

set_option doc.verso true

/-! Laws of the lists that an application can read from an output ({lit}`Output.Permits`) and of
the equivalence of outputs ({lit}`Output.Equivalent`, ADR 0034, D6): it is an equivalence
relation, equal outputs are equivalent, two outputs of one ranked result each are equivalent
exactly when their canonical forms are equal, and two outputs of the model can be equivalent
and not equal. -/

namespace Belay.Sqlite.Model

/-- For every two outputs: if they are equal, they are equivalent ({name}`Output.Equivalent`). -/
theorem Output.Equivalent.of_eq {first second : Output} (equal : first = second) :
    first.Equivalent second :=
  .inl equal

/-- For every three outputs: each output is equivalent to itself; if the first is equivalent to
the second, the second is equivalent to the first; and if the first is equivalent to the second
and the second to the third, the first is equivalent to the third. Proof sketch: equal outputs
return results exactly when the other does, and the same lists of permitted rows compose. -/
theorem Output.equivalent_equivalence : Equivalence Output.Equivalent where
  refl _ := .inl rfl
  symm
    | .inl equal => .inl equal.symm
    | .inr ⟨first, second, same⟩ => .inr ⟨second, first, fun list => (same list).symm⟩
  trans
    | .inl equal, later => equal ▸ later
    | .inr earlier, .inl equal => equal ▸ .inr earlier
    | .inr ⟨first, _, same⟩, .inr ⟨_, third, other⟩ =>
      .inr ⟨first, third, fun list => (same list).trans (other list)⟩

/-- For every two ranked results: the outputs of the two results ({name}`Output.rows`) are
equivalent exactly when the canonical forms of the results are equal
({name}`Bags.Ranked.canon`). So two outputs {name}`Output.rows` of results in canonical form are
equivalent exactly when they are equal. Other outputs of the model can be equivalent and not
equal ({lit}`Output.equivalent_not_equal`, below). Proof sketch: two rankings permit the same
lists exactly when their canonical forms are equal ({name}`Bags.Ranked.arrange_eq_iff_canon`). -/
theorem Output.equivalent_rows_iff (first second : Bags.Ranked (List Value)) :
    (Output.rows first).Equivalent (.rows second) ↔ first.canon = second.canon := by
  rw [← Bags.Ranked.arrange_eq_iff_canon]
  constructor
  · rintro (equal | ⟨_, _, same⟩)
    · cases equal
      rfl
    · exact Bags.ND.ext fun list => same list
  · intro same
    exact .inr ⟨trivial, trivial, fun list => by rw [Output.Permits, Output.Permits, same]⟩

/-- The output of one bag of the rows {lit}`[1]` and {lit}`[2]` and the choice between the two
orders of these rows ({name}`orderedResult`) are equivalent ({name}`Output.Equivalent`) and not
equal. Both are in the form that the model gives. So an application cannot tell apart all
outputs that differ, and a proof of equivalence of such outputs uses the laws of the bags, not
{lit}`decide`. Proof sketch: both outputs permit exactly the two orders of the rows
({name}`Bags.equivalent_but_canonical_results_differ`). -/
theorem Output.equivalent_not_equal :
    (Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]]).Equivalent
        (.oneOf [orderedResult [[.integer 1], [.integer 2]], orderedResult [[.integer 2], [.integer 1]]]) ∧
      Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]] ≠
        .oneOf [orderedResult [[.integer 1], [.integer 2]], orderedResult [[.integer 2], [.integer 1]]] := by
  have same := (Bags.equivalent_but_canonical_results_differ (α := List Value)
    (a := [.integer 1]) (b := [.integer 2]) (by decide)).1
  refine ⟨.inr ⟨trivial, ⟨by simp, fun _ _ => trivial⟩, fun list => ?_⟩, Output.noConfusion⟩
  have reads := congrFun same list
  simp only [Bags.observe_pure] at reads
  simp only [Output.Permits, List.mem_cons, List.not_mem_nil, or_false, orderedResult, List.map]
  rw [reads]
  exact Iff.rfl

end Belay.Sqlite.Model
