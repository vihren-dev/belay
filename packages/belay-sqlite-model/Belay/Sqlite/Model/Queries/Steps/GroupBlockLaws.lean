import Belay.Sqlite.Model.Queries.Steps.GroupBlock
import Belay.Sqlite.Model.Certificates.CertaintyChain

set_option doc.verso true

/-!
# The law and the certainty test of the composed step of a group

The readers of a group read rows of the group: the row of the evaluator
({name}`Belay.Sqlite.Model.Resolved.Query.groupRow`) is a row of the group, or the empty row of a
group without rows. So each reader is lawful ({lit}`readerStep_lawful`), and the combinators give
the law of {lit}`composedGroupStep` ({lit}`composedGroupStep_lawful`). Its certainty test
({lit}`composedGroupTest`) is true when the test of each call and of each reader is true.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each list of rows: its first row is a row of the list, or the list is empty and the row
is the empty row.
Proof sketch: by cases on the rows. -/
theorem headD_inRows : FallbackInRows (fun rows : GroupRows => rows.headD []) [] := by
  intro rows
  cases rows <;> simp

/-- For each context and query: the row of the evaluator for a group ({name}`Query.groupRow`) is
a row of the group, or the group is empty and the row is the empty row. Proof sketch: the
deciding row is a row that {name}`List.find?` gives, the last row or the first row. -/
theorem groupRow_inRows (context : EvalContext) (query : Query) :
    FallbackInRows (query.groupRow context) [] := by
  intro rows
  have last : rows.getLastD [] ∈ rows ∨ (rows = [] ∧ rows.getLastD [] = []) := by
    rcases List.eq_nil_or_concat rows with rfl | ⟨init, row, rfl⟩ <;> simp
  unfold Query.groupRow
  split
  · unfold Aggregate.decidingRow
    split
    all_goals try dsimp only
    all_goals first
      | exact headD_inRows rows
      | (split
         · exact last
         · cases found : List.find? _ rows with
           | none => exact headD_inRows rows
           | some row => exact .inl (List.mem_of_find?_eq_some found))
  · exact headD_inRows rows

/-- For each context, query and position: the row of the evaluator for the scalar result column
at the position ({name}`Query.columnFallback`) is a row of the group, or the group is empty and
the row is the empty row.
Proof sketch: the fallback is the first row or the row of the group, and each is in the rows. -/
theorem columnFallback_inRows (context : EvalContext) (query : Query) (index : Nat) :
    FallbackInRows (query.columnFallback context index) [] := by
  intro rows
  unfold Query.columnFallback
  split
  · exact headD_inRows rows
  · exact groupRow_inRows context query rows

/-- For each context, query, context of the readers and result column at a position: the step of
the column is lawful, and its form is {name}`Bag.ofList`.
Proof sketch: {name}`Step.lawful_transport` of the law of the reader or of the call. -/
theorem columnStep_lawful (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ column, (columnStep context query readers column).Lawful ∧
      ∀ rows, (columnStep context query readers column).form rows = Bag.ofList rows
  | (.scalar _, index) => ⟨by
      unfold columnStep scalarColumnStep
      exact Step.lawful_transport (readerStep_lawful _ (columnFallback_inRows context query index))
        fun _ _ _ => rfl, fun _ => rfl⟩
  | (.aggregate call, _) => ⟨by
      unfold columnStep aggregateColumnStep
      exact Step.lawful_transport (callStep_lawful context call) fun _ _ _ => rfl, fun _ => rfl⟩

/-- For each context, query, context of the readers and {lit}`ORDER BY` term at a position: the
step of the term is lawful, and its form is {name}`Bag.ofList`.
Proof sketch: the law of the reader of the row of the group, or of the fixed value. -/
theorem termStep_lawful (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ term, (termStep context query readers term).Lawful ∧
      ∀ rows, (termStep context query readers term).form rows = Bag.ofList rows
  | ({ key := .expression _, .. }, _) =>
    ⟨readerStep_lawful _ (groupRow_inRows context query), fun _ => rfl⟩
  | ({ key := .output _, .. }, _) => ⟨fixedStep_lawful _, fun _ => rfl⟩

/-- For each context, query, context of the readers and optional condition: the step of the
condition is lawful.
Proof sketch: the law of the reader of the row of the group, or of the fixed value. -/
theorem havingStep_lawful (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ having, (havingStep context query readers having).Lawful
  | some _ => readerStep_lawful _ (groupRow_inRows context query)
  | none => fixedStep_lawful _

/-- For each context, query and list of values of the calls: the readers of the group are
lawful. Proof sketch: {name}`Step.lawful_pair` and {name}`Step.lawful_allMap` over the laws of
each reader, and {name}`Step.lawful_mapOut` for the record. -/
theorem groupBlock_lawful (context : EvalContext) (query : Query) (values : List Value) :
    (groupBlock context query values).Lawful := by
  unfold groupBlock
  refine Step.lawful_mapOut ?_ fun _ => rfl
  refine Step.lawful_pair (Step.lawful_pair ?_ ?_ fun _ => rfl) (havingStep_lawful ..) ?_
  · exact Step.lawful_allMap _ _ _ (fun c _ => (columnStep_lawful context query _ c).1)
      fun c _ => (columnStep_lawful context query _ c).2
  · exact Step.lawful_allMap _ _ _ (fun t _ => (termStep_lawful context query _ t).1)
      fun t _ => (termStep_lawful context query _ t).2
  · intro rows
    cases query.having <;> rfl

/-- For each context and query: the step of the calls of a group is lawful.
Proof sketch: {name}`Step.lawful_allMap` with the law of each call. -/
theorem groupCallsStep_lawful (context : EvalContext) (query : Query) :
    (groupCallsStep context query).Lawful :=
  Step.lawful_allMap _ _ _ (fun call _ => callStep_lawful context call) fun _ _ _ => rfl

/-- For each context and query: the readers of a group meet the conditions of
{name}`Step.once` after the calls.
Proof sketch: the readers are lawful for each list of values, and the other conditions hold by
definition. -/
theorem groupBlock_blockLawful (context : EvalContext) (query : Query) :
    Step.BlockLawful (groupCallsStep context query) id
      (fun values => (groupBlock context query values).meaning)
      fun run => groupBlock context query ((groupCallsStep context query).shown run) :=
  ⟨fun _ => groupBlock_lawful .., fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For each context and query: the composed step of a group is lawful. Other proofs use it for
the law of the step of a group. Proof sketch: {name}`Step.lawful_once`, with the law of the calls
and of the readers. -/
theorem composedGroupStep_lawful (context : EvalContext) (query : Query) :
    (composedGroupStep context query).Lawful :=
  Step.lawful_once (groupCallsStep_lawful ..) (groupBlock_blockLawful ..)

/-- The certainty test of the step of a result column: the test of its reader or of its call. -/
def columnTest (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ column, CertaintyTest (columnStep context query readers column)
  | (.scalar expression, index) =>
    (CertaintyTest.readerStep (query.columnFallback context index) []
      (expression.eval readers ·)).transport _ _
  | (.aggregate call, _) => show CertaintyTest (aggregateColumnStep context call) from
    (callTest context call).transport (fun _ (choice : ColumnChoice) => choice.1)
      fun _ choice => (choice, none)

/-- The certainty test of the step of an {lit}`ORDER BY` term: the test of its reader. -/
def termTest (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ term, CertaintyTest (termStep context query readers term)
  | ({ key := .expression expression, .. }, _) =>
    CertaintyTest.readerStep (query.groupRow context) [] (expression.eval readers ·)
  | ({ key := .output _, .. }, _) => CertaintyTest.fixedStep _

/-- The certainty test of the step of an optional condition: the test of its reader. -/
def havingTest (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ having, CertaintyTest (havingStep context query readers having)
  | some condition => CertaintyTest.readerStep (query.groupRow context) []
      fun row => truthy (condition.eval readers row)
  | none => CertaintyTest.fixedStep _

/-- The certainty test of the readers of a group: true when the test of each reader is true. -/
def groupBlockTest (context : EvalContext) (query : Query) (values : List Value) :
    CertaintyTest (groupBlock context query values) :=
  (((CertaintyTest.allMap Bag.ofList _ (columnTest context query (query.readersContext context
      values)) query.columns.zipIdx).pair
    (CertaintyTest.allMap Bag.ofList _ (termTest context query (query.readersContext context
      values)) query.orderBy.zipIdx)).pair
    (havingTest context query (query.readersContext context values) query.having)).mapOut
    fun _ => rfl

/-- The certainty test of the composed step of a group: true on a group when the test of each
call is true on it and the test of each reader is true on it after the calls of the sample. -/
def composedGroupTest (context : EvalContext) (query : Query) :
    CertaintyTest (composedGroupStep context query) :=
  CertaintyTest.once (CertaintyTest.allMap Bag.ofList _ (callTest context) query.groupCalls)
    (fun run => groupBlockTest context query ((groupCallsStep context query).shown run))
    (groupCallsStep_lawful ..).valid_default (groupBlock_blockLawful ..)

end Belay.Sqlite.Model.Resolved
