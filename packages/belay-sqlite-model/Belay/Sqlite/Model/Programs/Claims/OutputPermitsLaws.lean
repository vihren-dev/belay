import Belay.Sqlite.Model.Programs.Claims.OutputPermits
import Belay.Sqlite.Model.Bags.Equivalence

set_option doc.verso true

/-! Laws of the lists that an application can read from an output ({lit}`Output.Permits`) and of
the equivalence of outputs ({lit}`Output.Equivalent`, ADR 0034, D6, ADR 0035, D9): it is
symmetric and transitive, and reflexive on each output that is not {lit}`Output.permitted`; equal
outputs that are not {lit}`Output.permitted` are equivalent, two outputs of one ranked result
each are equivalent exactly when their canonical forms are equal, and two outputs of the model
can be equivalent and not equal. -/

namespace Belay.Sqlite.Model

/-- For every two outputs: if they are equal and the first is not {name}`Output.permitted`
({name}`Output.isPermitted` is false), they are equivalent ({name}`Output.Equivalent`). -/
theorem Output.Equivalent.of_eq {first second : Output} (equal : first = second)
    (listed : first.isPermitted = false) : first.Equivalent second :=
  .inl ⟨equal, listed⟩

/-- For every output that is not {name}`Output.permitted` ({name}`Output.isPermitted` is false):
it is equivalent to itself. An output {name}`Output.permitted` is equivalent to no output
({lit}`Output.not_equivalent_permitted`, below). -/
theorem Output.Equivalent.refl {output : Output} (listed : output.isPermitted = false) :
    output.Equivalent output :=
  .inl ⟨rfl, listed⟩

/-- For every two outputs: if the first is equivalent to the second, the second is equivalent to
the first. Proof sketch: equal outputs that are not {name}`Output.permitted`, or the same lists of
permitted rows in the other order. -/
theorem Output.Equivalent.symm {first second : Output} :
    first.Equivalent second → second.Equivalent first
  | .inl ⟨equal, listed⟩ => .inl ⟨equal.symm, equal ▸ listed⟩
  | .inr ⟨first, second, same⟩ => .inr ⟨second, first, fun list => (same list).symm⟩

/-- For every three outputs: if the first is equivalent to the second and the second to the
third, the first is equivalent to the third. Proof sketch: an equality moves the other relation;
two equal sets of permitted lists compose. -/
theorem Output.Equivalent.trans {first second third : Output} :
    first.Equivalent second → second.Equivalent third → first.Equivalent third
  | .inl ⟨equal, _⟩, later => equal ▸ later
  | .inr earlier, .inl ⟨equal, _⟩ => equal ▸ .inr earlier
  | .inr ⟨first, _, same⟩, .inr ⟨_, third, other⟩ =>
    .inr ⟨first, third, fun list => (same list).trans (other list)⟩

/-- For every ranked result and every output: the output {name}`Output.permitted` of the result
is not equivalent to the output. Two queries whose results that SQLite may give differ can have
the same permitted result, so an application can tell them apart. Proof sketch: the output is not
{name}`Output.permitted` by the first case, and it returns no result by the second. -/
theorem Output.not_equivalent_permitted (result : Bags.Ranked (List Value)) (output : Output) :
    ¬ (Output.permitted result).Equivalent output := by
  rintro (⟨_, listed⟩ | ⟨returns, _⟩)
  · exact Bool.false_ne_true listed.symm
  · exact returns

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
  · rintro (⟨equal, _⟩ | ⟨_, _, same⟩)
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
