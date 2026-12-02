import Belay.Sqlite.Model.Queries.Steps.GroupBlockLaws
import Belay.Sqlite.Model.Certificates.CertaintyChain

set_option doc.verso true

/-!
# The certainty tests of the readers and of the composed step of a group

The certainty test of each reader of a group is the test of its reader step or of its call, and
the combinators give the test of the readers ({lit}`groupBlockTest`) and of the composed step
({lit}`composedGroupTest`): true when the test of each call and of each reader is true. The
decision of each test is a plain function of {lit}`GroupCertain.lean`, for example
{name}`Belay.Sqlite.Model.Resolved.groupRecordCertain`.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The certainty test of the step of a result column by its kind: the test of its reader or of
its call. -/
def columnTestCases (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ column, CertaintyTest (columnStep context query readers column)
  | (.scalar expression, index) =>
    (CertaintyTest.readerStep (query.columnFallback context index) []
      (expression.eval readers ·)).transport _ _
  | (.aggregate call, _) => show CertaintyTest (aggregateColumnStep context call) from
    (callTest context call).transport (fun _ (choice : ColumnChoice) => choice.1)
      fun _ choice => (choice, none)

/-- The certainty test of the step of a result column: {name}`columnTestCases`, whose decision is
{name}`columnCertain`. -/
def columnTest (context : EvalContext) (query : Query) (readers : EvalContext)
    (column : Output × Nat) : CertaintyTest (columnStep context query readers column) :=
  (columnTestCases context query readers column).withTest
    (columnCertain context query readers column) fun _ => by
      rcases column with ⟨_ | _, _⟩ <;> rfl

/-- The certainty test of the step of an {lit}`ORDER BY` term by its key: the test of its
reader. -/
def termTestCases (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ term, CertaintyTest (termStep context query readers term)
  | ({ key := .expression expression, .. }, _) =>
    CertaintyTest.readerStep (query.groupRow context) [] (expression.eval readers ·)
  | ({ key := .output _, .. }, _) => CertaintyTest.fixedStep _

/-- The certainty test of the step of an {lit}`ORDER BY` term: {name}`termTestCases`, whose
decision is {name}`termCertain`. -/
def termTest (context : EvalContext) (query : Query) (readers : EvalContext)
    (term : SortTerm × Nat) : CertaintyTest (termStep context query readers term) :=
  (termTestCases context query readers term).withTest (termCertain context query readers term)
    fun _ => by rcases term with ⟨⟨_ | _, _, _⟩, _⟩ <;> rfl

/-- The certainty test of the step of an optional condition by its form: the test of its
reader. -/
def havingTestCases (context : EvalContext) (query : Query) (readers : EvalContext) :
    ∀ having, CertaintyTest (havingStep context query readers having)
  | some condition => CertaintyTest.readerStep (query.groupRow context) []
      fun row => truthy (condition.eval readers row)
  | none => CertaintyTest.fixedStep _

/-- The certainty test of the step of an optional condition: {name}`havingTestCases`, whose
decision is {name}`havingCertain`. -/
def havingTest (context : EvalContext) (query : Query) (readers : EvalContext)
    (having : Option Expr) : CertaintyTest (havingStep context query readers having) :=
  (havingTestCases context query readers having).withTest
    (havingCertain context query readers having) fun _ => by cases having <;> rfl

/-- The certainty test of the readers of a group: true when the test of each reader is true. Its
decision is {name}`groupBlockCertain`. -/
def groupBlockTest (context : EvalContext) (query : Query) (values : List Value) :
    CertaintyTest (groupBlock context query values) :=
  (show CertaintyTest (groupBlock context query values) from
    (((CertaintyTest.allMap Bag.ofList _ (columnTest context query (query.readersContext context
      values)) query.columns.zipIdx).pair
    (CertaintyTest.allMap Bag.ofList _ (termTest context query (query.readersContext context
      values)) query.orderBy.zipIdx)).pair
    (havingTest context query (query.readersContext context values) query.having)).mapOut
    fun _ => rfl).withTest (groupBlockCertain context query values) fun _ => rfl

/-- For each context, query and group: the values that the sample of the calls of the group shows
are the values of the calls with the default choices ({name}`Query.groupCallValues`). Proof
sketch: induction on the calls; the step of each call runs {name}`Aggregate.eval` with the default
choice. -/
theorem groupCallsStep_shown_sample (context : EvalContext) (query : Query) (rows : GroupRows) :
    (groupCallsStep context query).shown ((groupCallsStep context query).sample rows) =
      query.groupCallValues context rows := by
  show List.zipWith (fun s r => s.shown r) (query.groupCalls.map (callStep context))
      (List.zipWith (fun s c => s.stepWith rows c) (query.groupCalls.map (callStep context))
        ((query.groupCalls.map (callStep context)).map fun s => s.default rows)) =
    query.groupCalls.map fun call => call.eval context rows
  generalize query.groupCalls = calls
  induction calls with
  | nil => rfl
  | cons call rest ih => exact congrArg (call.eval context rows :: ·) ih

/-- The certainty test of the composed step of a group: true on a group when the test of each
call is true on it and the test of each reader is true on it after the calls of the sample. Its
decision is {name}`groupRecordCertain`. -/
def composedGroupTest (context : EvalContext) (query : Query) :
    CertaintyTest (composedGroupStep context query) :=
  (CertaintyTest.once (CertaintyTest.allMap Bag.ofList _ (callTest context) query.groupCalls)
    (fun run => groupBlockTest context query ((groupCallsStep context query).shown run))
    (groupCallsStep_lawful ..).valid_default (groupBlock_blockLawful ..)).withTest
    (groupRecordCertain context query) fun rows => by
      show _ = ((query.groupCalls.all fun call => (callTest context call).test rows) &&
        (groupBlockTest context query ((groupCallsStep context query).shown
          ((groupCallsStep context query).sample rows))).test rows)
      rw [groupCallsStep_shown_sample]
      rfl

end Belay.Sqlite.Model.Resolved
