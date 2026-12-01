import Belay.Sqlite.Programs.Claims.ExecutionStep
import Belay.Sqlite.Programs.Scripts.Success

set_option doc.verso true

/-! The compiled check of one output, without the results that an
{name}`Belay.Sqlite.Model.Output.permitted` does not list (ADR 0035 D9, rule (p2)). The kernel
decisions of {name}`Belay.Sqlite.OutputChoice.Checked` and
{name}`Belay.Sqlite.Sql.ExecutionSucceeds` are classical at such an output, so the compiled code,
such as the screen of the counterexample search, uses this check. It gives false at a permitted
output: a true result is a proof, and a false result is a proof only for outputs that list their
results. -/

namespace Belay.Sqlite
open Model

/-- The compiled form of {name}`OutputChoice.Checked`: the test holds for the raw output and, after
{name}`Output.oneOf`, for the rows of every listed result. It is false for an
{name}`Output.permitted`, because the results that it permits are not listed. -/
def OutputChoice.checkedWithoutPermitted (test : Output → Bool) (actual : Output) : Bool :=
  test actual && match actual with
  | .oneOf alternatives => alternatives.all fun rows => test (.rows rows)
  | .permitted _ => false
  | .done _ | .rows _ | .error _ | .unmodeled _ => true

/-- An output lists its results when the output is not a permitted output and the predicate
{lit}`listed` holds for each observation of the output. This is the premise under which the
compiled checks are exact. -/
def OutputChoice.Listed (permits : Bags.Ranked (List Value) → Prop) (actual : Output)
    (listed : Output → Prop) : Prop :=
  actual.isPermitted = false ∧ ∀ selected, OutputChoice permits actual selected → listed selected

/-- For every predicate of permitted results, every proposition and test of outputs, every
predicate {lit}`listed` of outputs and every output: when the test of each observation of the output
is true exactly when the proposition and {lit}`listed` hold for it, the compiled check is true
exactly when {name}`OutputChoice.Checked` holds and the output lists its results
({name}`OutputChoice.Listed`). Plain words: the compiled check is exact for an output that is not
permitted when {lit}`listed` holds on each observation, and false for a permitted output. Proof
sketch: cases on the output; the observations are the output and, after {name}`Output.oneOf`, the
rows of each listed result. -/
theorem OutputChoice.checkedWithoutPermitted_iff {permits : Bags.Ranked (List Value) → Prop}
    {predicate listed : Output → Prop} {test : Output → Bool} {actual : Output}
    (each : ∀ selected, OutputChoice permits actual selected →
      (test selected = true ↔ predicate selected ∧ listed selected)) :
    OutputChoice.checkedWithoutPermitted test actual = true ↔
      OutputChoice.Checked permits predicate actual ∧
          OutputChoice.Listed permits actual listed := by
  have own := each actual (.actual actual)
  cases actual with
  | oneOf alternatives =>
    have rows (result) (member : result ∈ alternatives) := each (.rows result) (.rows member)
    simp only [OutputChoice.checkedWithoutPermitted, OutputChoice.Checked, OutputChoice.Listed,
      Output.isPermitted, Bool.and_eq_true, List.all_eq_true, own, true_and]
    constructor
    · rintro ⟨⟨raw, extra⟩, all⟩
      refine ⟨⟨raw, fun result member => ((rows result member).mp (all result member)).1⟩, ?_⟩
      rintro selected (same | ⟨result, member, rfl⟩)
      · cases same; exact extra
      · exact ((rows result member).mp (all result member)).2
    · rintro ⟨⟨raw, alternativesHold⟩, holds⟩
      refine ⟨⟨raw, holds _ (.actual _)⟩, fun result member => (rows result member).mpr
        ⟨alternativesHold result member, holds _ (.rows member)⟩⟩
  | permitted _ => simp [OutputChoice.checkedWithoutPermitted, OutputChoice.Listed,
      Output.isPermitted]
  | done _ | rows _ | error _ | unmodeled _ =>
    simp only [OutputChoice.checkedWithoutPermitted, OutputChoice.Checked, OutputChoice.Listed,
      Output.isPermitted, Bool.and_true, own, and_true, true_and]
    constructor
    · rintro ⟨raw, extra⟩
      refine ⟨raw, ?_⟩
      rintro selected (same | concrete)
      · cases same; exact extra
      · exact concrete.elim
    · rintro ⟨raw, holds⟩
      exact ⟨raw, holds _ (.actual _)⟩

/-- The compiled form of {name}`Sql.ExecutionSucceeds`: the output is no error and the compiled
check of its observations ({name}`OutputChoice.checkedWithoutPermitted`) is true. -/
def Sql.executionSucceedsWithoutPermitted (test : Output → Bool) (output : Output) : Bool :=
  !output.isError && OutputChoice.checkedWithoutPermitted test output

/-- For every predicate of permitted results, every continuation, test and predicate {lit}`listed`
of outputs and every output: when the test of each observation is true exactly when the
continuation and {lit}`listed` hold for it, the compiled check of success is true exactly when
{name}`Sql.ExecutionSucceeds` holds and the output lists its results. Plain words: as
{name}`OutputChoice.checkedWithoutPermitted_iff`, with the condition that the output is no error.
Proof sketch: {name}`Sql.ExecutionSucceeds` is that condition and {name}`OutputChoice.Checked`. -/
theorem Sql.executionSucceedsWithoutPermitted_iff {permits : Bags.Ranked (List Value) → Prop}
    {continuation listed : Output → Prop} {test : Output → Bool} {output : Output}
    (each : ∀ selected, OutputChoice permits output selected →
      (test selected = true ↔ continuation selected ∧ listed selected)) :
    Sql.executionSucceedsWithoutPermitted test output = true ↔
      Sql.ExecutionSucceeds permits continuation output ∧
          OutputChoice.Listed permits output listed := by
  have checked := OutputChoice.checkedWithoutPermitted_iff each
  have same : Sql.ExecutionSucceeds permits continuation output ↔
      output.isError = false ∧ OutputChoice.Checked permits continuation output := by
    cases output <;> rfl
  simp only [Sql.executionSucceedsWithoutPermitted, Bool.and_eq_true, Bool.not_eq_true',
    checked, same, and_assoc]

end Belay.Sqlite
