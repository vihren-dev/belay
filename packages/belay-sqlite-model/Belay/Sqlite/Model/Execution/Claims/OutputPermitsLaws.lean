module

public import Belay.Sqlite.Model.Execution.Claims.OutputPermits
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalUnique
import Belay.Sqlite.Model.Bags.EquivalenceLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputPermits
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! Equivalence compares the observable lists of each successful query. -/

namespace Belay.Sqlite.Model

/-- Each output with its statement's meaning is equivalent to itself. Proof sketch: each
observation agrees with itself. -/
theorem Output.Equivalent.refl (permits : Bags.Ranked (List Value) → Prop) (output : Output) :
    output.Equivalent permits permits output := ⟨rfl, fun _ => Iff.rfl⟩

/-- Equal outputs with the same meaning are equivalent. Proof sketch: substitute the equality. -/
theorem Output.Equivalent.of_eq (permits : Bags.Ranked (List Value) → Prop) {first second : Output}
    (equal : first = second) : first.Equivalent permits permits second :=
  equal ▸ Output.Equivalent.refl permits first

/-- Equivalent observations are equivalent in the reverse direction, with each output's own
predicate. Proof sketch: reverse both observation equalities. -/
theorem Output.Equivalent.symm {left right : Bags.Ranked (List Value) → Prop}
    {first second : Output} (same : first.Equivalent left right second) :
    second.Equivalent right left first := ⟨same.1.symm, fun list => (same.2 list).symm⟩

/-- If the first two observations and the last two observations are equivalent, the first and
last are equivalent. Proof sketch: compose both observation equalities. -/
theorem Output.Equivalent.trans {left middle right : Bags.Ranked (List Value) → Prop}
    {first second third : Output} (a : first.Equivalent left middle second)
    (b : second.Equivalent middle right third) : first.Equivalent left right third :=
  ⟨a.1.trans b.1, fun list => (a.2 list).trans (b.2 list)⟩

/-- For a fixed meaning, output equivalence is reflexive, symmetric and transitive.
Proof sketch: use the three observation laws. -/
theorem Output.equivalent_equivalence (permits : Bags.Ranked (List Value) → Prop) :
    Equivalence (Output.Equivalent permits permits) :=
  ⟨Output.Equivalent.refl permits, Output.Equivalent.symm, Output.Equivalent.trans⟩

/-- Two single ranked results are equivalent exactly when their canonical forms agree.
Proof sketch: two rankings permit the same lists exactly when their canonical forms agree. -/
theorem Output.equivalent_rows_iff (left right : Bags.Ranked (List Value) → Prop)
    (first second : Bags.Ranked (List Value)) :
    (Output.rows first).Equivalent left right (.rows second) ↔ first.canon = second.canon := by
  rw [← Bags.Ranked.arrange_eq_iff_canon]
  exact ⟨fun same => Bags.ND.ext same.2, fun same =>
    ⟨rfl, fun list => iff_of_eq (congrFun same list)⟩⟩

/-- An unordered pair and a choice of its two orders permit the same lists, although the
outputs differ. Proof sketch: the arrangements of the pair are its two orders. -/
theorem Output.equivalent_not_equal (left right : Bags.Ranked (List Value) → Prop) :
    (Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]]).Equivalent left right
        (.oneOf [orderedResult [[.integer 1], [.integer 2]],
          orderedResult [[.integer 2], [.integer 1]]]) ∧
      Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]] ≠
        .oneOf [orderedResult [[.integer 1], [.integer 2]],
          orderedResult [[.integer 2], [.integer 1]]] := by
  have same := (Bags.equivalent_but_canonical_results_differ (α := List Value)
    (a := [.integer 1]) (b := [.integer 2]) (by simp)).1
  refine ⟨⟨rfl, fun list => ?_⟩, Output.noConfusion⟩
  have reads := congrFun same list
  simp only [Bags.observe_pure] at reads
  simp only [Output.Permits, List.mem_cons, List.not_mem_nil, or_false, orderedResult, List.map]
  rw [reads]
  exact Bags.observe_iff _ _

end Belay.Sqlite.Model
