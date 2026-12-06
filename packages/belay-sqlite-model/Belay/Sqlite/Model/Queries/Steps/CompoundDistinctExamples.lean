import Belay.Sqlite.Model.Queries.Steps.CompoundFoldLaws
import Belay.Sqlite.Model.Queries.Evaluation.QueryResults
import Belay.Sqlite.Model.Queries.Evaluation.CompoundExamples
import Belay.Sqlite.Model.Queries.Evaluation.CompoundRun

set_option doc.verso true

/-! Check representative selection and the default compound records on concrete operand lists. -/

namespace Belay.Sqlite.Model.Resolved.CompoundDistinctExamples

/-- The lowercase row. The examples pair it with the uppercase row to check which spelling
each operator keeps under NOCASE. -/
private def lower : List Value := [.text [97]]

/-- The uppercase member of the same class. -/
private def upper : List Value := [.text [65]]

/-- UNION can keep either spelling by arranging its full input. -/
example : CompoundOperator.union.combine [.nocase] [lower] [upper] = [lower] ∧
    CompoundOperator.union.validChoice [lower] [upper] (some [upper, lower]) = true ∧
    CompoundOperator.union.combine [.nocase] [lower] [upper] (some [upper, lower]) = [upper] := by
  decide +kernel

/-- INTERSECT keeps the matching left spelling and rejects swapping in the right spelling. -/
example : CompoundOperator.intersect.combine [.nocase] [lower] [upper] = [lower] ∧
    CompoundOperator.intersect.validChoice [lower] [upper] (some [upper]) = false := by
  decide +kernel

/-- EXCEPT removes a matching spelling. With an unrelated right row it keeps the left spelling
and rejects replacing it with a different spelling. -/
example : CompoundOperator.except.combine [.nocase] [lower] [upper] = [] ∧
    CompoundOperator.except.combine [.nocase] [lower] [[]] = [lower] ∧
    CompoundOperator.except.validChoice [lower] [[]] (some [upper]) = false := by decide +kernel

/-- A UNION ALL chain preserves multiplicity. The default records read the combined rows in
written order. -/
example : let ctx : EvalContext := { EvalContext.plain 0 with subqueries := fun i _ =>
              { rows := if i == 0 then [upper, upper] else [lower], fault := .none } }
    let compound : Compound := ⟨0, [(.unionAll, 1)], [.nocase]⟩
    let q := CompoundExamples.literals []
    compound.combined ctx [] = ([upper, upper, lower], true) ∧
      q.compoundRecords ctx compound [] = [(upper, []), (upper, []), (lower, [])] := by
  decide +kernel

/-- The temporary-table fold reads its choice at the right-term index. Under NOCASE the
default keeps the left spelling. A permutation at index three keeps the right spelling. -/
example :
    let ctx := { EvalContext.plain 0 with subqueries := fun _ _ =>
      { rows := [[.text [65]]], fault := .none } }
    let cmp : Compound := ⟨0, [(.union, 3)], [.nocase]⟩
    let start := ([[Value.text [97]]], RunEnd.done)
    let choices : OperandChoices := fun i op => match op with
      | .union => if i == 3 then some [[.text [65]], [.text [97]]] else none
      | .unionAll => ()
      | .intersect | .except => none
    (fillSteps ctx cmp [] start cmp.rest).1 = [[.text [97]]] ∧
      (fillSteps ctx cmp [] start cmp.rest choices).1 = [[.text [65]]] := by decide +kernel

end Belay.Sqlite.Model.Resolved.CompoundDistinctExamples
