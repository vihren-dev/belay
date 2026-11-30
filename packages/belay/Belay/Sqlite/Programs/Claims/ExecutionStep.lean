import Belay.Sqlite.Programs.Claims.PermittedDecision
import Belay.Sqlite.Programs.Reasoning.ExecutionWP

set_option doc.verso true

namespace Belay.Sqlite
open Model

/-- The condition on one execution of a continuing step: the predicate holds for the raw output,
for every concrete rows result that a raw {name}`Output.oneOf` lists (an empty list adds no such
condition), and, for a raw {name}`Output.permitted`, for the rows of every result that
{lit}`permits` holds for (ADR 0035 D9, rule (p2)). -/
def OutputChoice.Checked (permits : Bags.Ranked (List Value) → Prop) (predicate : Output → Prop)
    (actual : Output) : Prop :=
  predicate actual ∧ match actual with
  | .oneOf alternatives => ∀ rows ∈ alternatives, predicate (.rows rows)
  | .permitted _ => ∀ rows, permits rows → predicate (.rows rows)
  | .done _ | .rows _ | .error _ | .unmodeled _ => True

/-- For every predicate of permitted results, requiring a predicate for every permitted
observation is exactly {name}`OutputChoice.Checked`: the actual raw output, every concrete rows
alternative, and the rows of every permitted result of an {name}`Output.permitted`. Proof sketch:
unfold the cases of {name}`OutputChoice`. -/
theorem OutputChoice.forall_iff (permits : Bags.Ranked (List Value) → Prop) (actual : Output)
    (predicate : Output → Prop) :
    (∀ selected, OutputChoice permits actual selected → predicate selected) ↔
      OutputChoice.Checked permits predicate actual := by
  constructor
  · intro all
    refine ⟨all actual (.actual actual), ?_⟩
    cases actual with
    | oneOf alternatives => exact fun rows member => all (.rows rows) (.rows member)
    | permitted _ => exact fun rows holds => all (.rows rows) (.permitted holds)
    | done _ | rows _ | error _ | unmodeled _ => trivial
  · rintro ⟨raw, added⟩ selected choice
    rcases choice with same | concrete
    · cases same; exact raw
    · cases actual with
      | oneOf rows =>
        obtain ⟨result, member, rfl⟩ := concrete
        exact added result member
      | permitted _ =>
        obtain ⟨result, holds, rfl⟩ := concrete
        exact added result holds
      | done _ | rows _ | error _ | unmodeled _ => exact concrete.elim

/-- A stopped step cannot satisfy any postcondition. The existing trace and reason do not
make the obligation vacuous. Proof sketch: its actual stopped branch has no value. -/
theorem Sql.check_stopped {α : Type} {statement values} {rest : Output → Sql α}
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
theorem Sql.check_continued {α : Type} {statement values} {rest : Output → Sql α}
    {state : ExecutionContext} {actual connection others} (step : runScriptStep runContext state.clock
      state.index state.connection statement values = .continued actual connection others)
    (post : α → ExecutionContext → Prop) :
    (Sql.exec statement values rest).check post state ↔
      ∀ found ∈ (RunStep.continued actual connection others).executions, ∀ selected,
        OutputChoice (runScriptPermits runContext state.clock state.index state.connection statement
          values) found.output selected →
        (rest selected).check post (state.next selected found.next) := by
  constructor
  · intro checked found member selected choice result later
    have holds := checked _ (Sql.Branch.continued step member choice later)
    simpa only [ExecutionContext.finish_prepend state selected found.next result] using holds
  · intro checked result branch
    obtain ⟨found, member, selected, later, choice, nextBranch, rfl⟩ :=
      (Sql.branch_continued_executions_iff step result).mp branch
    simpa only [ExecutionContext.finish_prepend state selected found.next later] using
      checked found member selected choice later nextBranch

/-- The condition {name}`OutputChoice.Checked` is decidable when the predicate is: in the kernel
for each output but {name}`Output.permitted`, whose condition quantifies over results that are
not listed. That case uses classical logic, so the kernel cannot evaluate it, and the instance
is not compiled; {lit}`Sql.checkWithoutPermitted` is the compiled check. Use it through
{lit}`Sql.decidableCheck`. -/
noncomputable instance OutputChoice.decidableChecked (permits : Bags.Ranked (List Value) → Prop)
    (predicate : Output → Prop) [DecidablePred predicate] (actual : Output) :
    Decidable (OutputChoice.Checked permits predicate actual) := by
  unfold OutputChoice.Checked
  cases actual <;> dsimp
  case permitted => exact PermittedResults.decideClassically _
  all_goals infer_instance

/-- The exact finite proof obligations for an execution step: an unmodeled step fails; a continued
step checks, for each of its executions, the raw continuation, all listed concrete alternatives and,
after {name}`Output.permitted`, the rows of each result that {name}`runScriptPermits` holds for,
each with the next connection of that execution. Modeled SQL errors impose no separate restriction.
Proof sketch: combine the branch step characterization with the permitted-output cases
({name}`OutputChoice.forall_iff`). -/
theorem Sql.check_exec {α : Type} (statement values) (rest : Output → Sql α)
    (post : α → ExecutionContext → Prop) (state : ExecutionContext) :
    (Sql.exec statement values rest).check post state ↔
      match runScriptStep runContext state.clock state.index state.connection statement values with
      | .ended _ => False
      | .continued actual connection others =>
        ∀ found ∈ (RunStep.continued actual connection others).executions,
          (rest found.output).check post (state.next found.output found.next) ∧ match found.output with
          | .oneOf alternatives => ∀ rows ∈ alternatives,
            (rest (.rows rows)).check post (state.next (.rows rows) found.next)
          | .permitted _ => ∀ rows, runScriptPermits runContext state.clock state.index
              state.connection statement values rows →
            (rest (.rows rows)).check post (state.next (.rows rows) found.next)
          | .done _ | .rows _ | .error _ | .unmodeled _ => True := by
  split
  · rename_i reason step
    exact iff_false_intro (Sql.check_stopped step post)
  · rename_i actual connection others step
    exact (Sql.check_continued step post).trans
      (forall_congr' fun found => forall_congr' fun _ => OutputChoice.forall_iff _ found.output _)

/-- A finite SQL program and decidable postcondition admit kernel-checked decisions of
{name}`Sql.check`. The finite step characterization supplies the algorithm; every execution and
every actual and concrete continuation remains checked. Use it for concrete proof fixtures. At a
step whose output is {name}`Output.permitted` the decision is classical
({name}`OutputChoice.decidableChecked`), so {lit}`decide` does not close such a goal: prove it by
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
      letI (found : StatementExecution) (output : Output) :=
        Sql.decidableCheck (rest output) post (state.next output found.next)
      have finite := (Sql.check_continued (rest := rest) step post).trans
        (forall_congr' fun found => forall_congr' fun _ => OutputChoice.forall_iff _ found.output _)
      apply @decidable_of_iff _ _ finite.symm ?_
      exact List.decidableBAll
        (fun found : StatementExecution => OutputChoice.Checked
          (runScriptPermits runContext state.clock state.index state.connection statement values)
          (fun output => (rest output).check post (state.next output found.next)) found.output) _
termination_by structural program

end Belay.Sqlite
