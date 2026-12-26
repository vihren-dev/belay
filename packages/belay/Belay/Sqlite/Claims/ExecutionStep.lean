import Belay.Sqlite.Claims.ReplyChecks
import Belay.Sqlite.Claims.WeakestPrecondition

set_option doc.verso true

namespace Belay.Sqlite
open Model

/-- A stopped step cannot satisfy any postcondition. The existing trace and reason do not
make the obligation vacuous. Proof sketch: its actual stopped branch has no value. -/
theorem Sql.check_stopped {α : Type} {statement values} {rest : Reply → Sql α}
    {state : ExecutionContext} {reason : String} (step : runScriptStep runContext state.clock
      state.index state.connection statement values = .ended reason)
    (post : α → ExecutionContext → Prop) : ¬ (Sql.exec statement values rest).check post state := by
  intro checked
  exact checked _ (.stopped step)

/-- For a continuing step, checking its program is exactly checking, for every execution of the
statement ({name}`RunStep.executions`) and every permitted observation of that execution's output,
the continuation at the context reached by that execution: its next connection, with the chosen
output appended to the existing trace. A statement with no execution adds no condition here.
Proof sketch: invert the branch relation and move the first output into
{name}`ExecutionContext.next`. -/
theorem Sql.check_continued {α : Type} {statement values} {rest : Reply → Sql α}
    {state : ExecutionContext} {actual connection others} (step : runScriptStep runContext state.clock
      state.index state.connection statement values = .continued actual connection others)
    (post : α → ExecutionContext → Prop) :
    (Sql.exec statement values rest).check post state ↔
      ∀ found ∈ (RunStep.continued actual connection others).executions, ∀ selected,
        Reply.Allowed (runScriptPermits runContext state.clock state.index state.connection statement
          values) found.output selected →
        (rest selected).check post (state.next found.output selected found.next) := by
  constructor
  · intro checked found member selected choice result later
    have holds := checked _ (Sql.Branch.continued step member choice later)
    simpa only [ExecutionContext.finish_prepend state found.output selected found.next result] using holds
  · intro checked result branch
    obtain ⟨found, member, selected, later, choice, nextBranch, rfl⟩ :=
      (Sql.branch_continued_executions_iff step result).mp branch
    simpa only [ExecutionContext.finish_prepend state found.output selected found.next later] using
      checked found member selected choice later nextBranch

/-- Checking an issued statement fails if it stops. For a continuing step,
every execution must satisfy {name}`Reply.Checked` for the continuation at its
concrete reply and successor. Proof sketch: use {name}`Sql.check_continued`
and {name}`Reply.checked_iff` for each execution. -/
theorem Sql.check_exec {α : Type} (statement values) (rest : Reply → Sql α)
    (post : α → ExecutionContext → Prop) (state : ExecutionContext) :
    (Sql.exec statement values rest).check post state ↔
      match runScriptStep runContext state.clock state.index state.connection statement values with
      | .ended _ => False
      | .continued actual connection others =>
        ∀ found ∈ (RunStep.continued actual connection others).executions,
          Reply.Checked (runScriptPermits runContext state.clock state.index
            state.connection statement values)
            (fun r => (rest r).check post (state.next found.output r found.next)) found.output := by
  split
  · rename_i reason step
    exact iff_false_intro (Sql.check_stopped step post)
  · rename_i actual connection others step
    exact (Sql.check_continued step post).trans
      (forall_congr' fun found => forall_congr' fun member =>
        (Reply.checked_iff _ _ _ (Reply.continued_sample step found member)).symm)

/-- A finite SQL program and decidable postcondition admit kernel-checked decisions of
{name}`Sql.check`. The finite step characterization supplies the algorithm; every execution and
every concrete continuation remains checked. Use it for concrete proof fixtures. At a
step whose output is {name}`Output.permitted` the decision is classical
({name}`Reply.decidableChecked`), so {lit}`decide` does not close such a goal: prove it by
hand over {name}`runScriptPermits`. -/
noncomputable instance Sql.decidableCheck {α : Type} (program : Sql α)
    (post : α → ExecutionContext → Prop)
    [∀ value state, Decidable (post value state)] (state : ExecutionContext) :
    Decidable (program.check post state) :=
  match program with
  | .pure value => decidable_of_iff (post value state) (Sql.check_pure value post state).symm
  | .exec statement values rest =>
    match step : runScriptStep runContext state.clock state.index state.connection statement values with
    | .ended reason => isFalse (Sql.check_stopped step post)
    | .continued actual connection others => by
      letI (found : StatementExecution) (output : Reply) :=
        Sql.decidableCheck (rest output) post (state.next found.output output found.next)
      have finite := (Sql.check_continued (rest := rest) step post).trans
        (forall_congr' fun found => forall_congr' fun member =>
        (Reply.checked_iff _ _ _ (Reply.continued_sample step found member)).symm)
      apply @decidable_of_iff _ _ finite.symm ?_
      exact List.decidableBAll
        (fun found : StatementExecution => Reply.Checked
          (runScriptPermits runContext state.clock state.index state.connection statement values)
          (fun output => (rest output).check post (state.next found.output output found.next)) found.output) _
termination_by structural program

end Belay.Sqlite
