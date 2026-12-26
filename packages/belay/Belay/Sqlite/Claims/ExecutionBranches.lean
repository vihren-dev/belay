import Belay.Sqlite.Claims.ReplySingleton
import Belay.Sqlite.Program.RunLaws

set_option doc.verso true

namespace Belay.Sqlite
open Model

/-- For a clock, index, connection, statement and bound values, an execution
is witnessed if either of these conditions holds.

* There are an output, a successor and further executions such that
  {name}`runScriptStep` with {name}`runContext` continues with those values
  and {name}`RunStep.executions` contains the execution.
* The execution belongs to {name}`partialExecutions` at the same inputs.
  A coverage gap remains possible. -/
def Sql.Witnessed (clock : Option Clock) (index : Nat) (connection : Connection)
    (statement : Syntax.Statement) (values : List Value) (found : StatementExecution) : Prop :=
  (∃ output next others, runScriptStep runContext clock index connection statement values =
    .continued output next others ∧ found ∈ (RunStep.continued output next others).executions) ∨
    found ∈ partialExecutions runContext clock index connection statement values

/-- A complete execution branch from the supplied clock, index and full connection.
Pure returns immediately. A stopping model step retains its reason and connection and
returns no value. A continued step chooses one of the executions of its statement
({name}`RunStep.executions`) and an allowed observation of that execution's output
({name}`Reply.Allowed` with {name}`runScriptPermits` of the step), passes the
observation to the continuation, which runs from the connection of that execution, and records the
observation in the trace. SQL errors continue in the same way as other modeled outputs. Every step
uses {name}`runScriptStep`. If that listing ends, {name}`partialExecutions`
can supply additional branches, each with its own successor. -/
inductive Sql.Branch {α : Type} : Sql α → Option Clock → Nat → Connection → SqlRun α → Prop where
  /-- Pure returns its value without changing the connection or producing an output. -/
  | pure (value : α) (clock : Option Clock) (index : Nat) (connection : Connection) :
      Branch (.pure value) clock index connection { outputs := [], connection, value := some value }
  /-- A stopping step records its reason and does not execute the continuation. -/
  | stopped {statement values rest clock index connection reason}
      (step : runScriptStep runContext clock index connection statement values = .ended reason) :
      Branch (.exec statement values rest) clock index connection
        { outputs := [.unmodeled reason], connection, value := none }
  /-- A continued step passes the selected output of the chosen execution and the exact next
  connection of that execution to the next program, at the next index with the same clock, and
  prefixes that output to its trace. -/
  | continued {statement values rest clock index connection actual next others found selected result}
      (step : runScriptStep runContext clock index connection statement values = .continued actual next others)
      (member : found ∈ (RunStep.continued actual next others).executions)
      (choice : Reply.Allowed (runScriptPermits runContext clock index connection statement values)
        found.output selected)
      (later : Branch (rest selected) clock (index + 1) found.next result) :
      Branch (.exec statement values rest) clock index connection
        { result with outputs := found.output :: result.outputs, replies := selected :: result.replies }
  /-- A covered order can return its reply and successor even when a sibling stops. -/
  | covered {statement values rest clock index connection reason found selected result}
      (step : runScriptStep runContext clock index connection statement values = .ended reason)
      (member : found ∈ partialExecutions runContext clock index connection statement values)
      (choice : Reply.Allowed (runScriptPermits runContext clock index connection statement values)
        found.output selected)
      (later : Branch (rest selected) clock (index + 1) found.next result) :
      Branch (.exec statement values rest) clock index connection
        { result with outputs := found.output :: result.outputs, replies := selected :: result.replies }

/-- A continued step with the model's own execution: the branch that passes the selected output
of the step's own output and its next connection. It is {name}`Sql.Branch.continued` with the first
execution of the step. Proof sketch: the own execution is the head of the executions. -/
theorem Sql.Branch.continued_own {α : Type} {statement values rest clock index connection actual next others selected}
    {result : SqlRun α}
    (step : runScriptStep runContext clock index connection statement values = .continued actual next others)
    (choice : Reply.Allowed (runScriptPermits runContext clock index connection statement values)
      actual selected)
    (later : Branch (rest selected) clock (index + 1) next result) :
    Branch (.exec statement values rest) clock index connection
      { result with outputs := actual :: result.outputs, replies := selected :: result.replies } :=
  .continued (found := { output := actual, next }) step (by simp [RunStep.executions]) choice later

/-- Every actual run is a permitted branch, for every program, clock, starting index and
connection. Thus the branch set is never empty, even when the run stops unmodeled.
Proof sketch: induction on the program uses the sample of the first execution. -/
theorem Sql.Branch.actual {α : Type} (program : Sql α) :
    ∀ clock index connection, program.Branch clock index connection (program.runFrom clock index connection) := by
  induction program with
  | pure value => exact fun clock index connection => .pure value clock index connection
  | exec statement values rest later =>
    intro clock index connection
    simp only [Sql.runFrom]
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason => exact .stopped step
    | continued output next others =>
      obtain ⟨reply, hs⟩ := Reply.continued_sample step {output, next} List.mem_cons_self
      change Reply.sample? output = some reply at hs
      simp only [hs]
      exact Sql.Branch.continued_own step (Reply.sample_allowed _ _ hs) (later reply clock (index + 1) next)

/-- For every pure program and proposed result, the branch relation holds exactly when
that result returns the pure value, leaves the full connection unchanged, and has no outputs.
Proof sketch: invert the sole branch constructor for a pure program. -/
theorem Sql.branch_pure_iff {α : Type} (value : α) (clock : Option Clock) (index : Nat)
    (connection : Connection) (result : SqlRun α) :
    (Sql.pure value).Branch clock index connection result ↔
      result = { outputs := [], connection, value := some value } := by
  constructor
  · intro branch; cases branch; rfl
  · rintro rfl; exact .pure value clock index connection

/-- For every incomplete step, a branch either records the stated gap or selects
a member of {name}`partialExecutions`, an allowed reply and a continuation at its
successor. Proof sketch: invert the branch constructors and exclude a complete step. -/
theorem Sql.branch_stopped_iff {α : Type} {statement values} {rest : Reply → Sql α}
    {clock index connection reason} (step :
      runScriptStep runContext clock index connection statement values = .ended reason)
    (result : SqlRun α) : (.exec statement values rest : Sql α).Branch clock index connection result ↔
      result = { outputs := [.unmodeled reason], connection, value := none } ∨
      ∃ found ∈ partialExecutions runContext clock index connection statement values, ∃ selected later,
        Reply.Allowed (runScriptPermits runContext clock index connection statement values)
          found.output selected ∧
        (rest selected).Branch clock (index + 1) found.next later ∧
        result = { later with outputs := found.output :: later.outputs, replies := selected :: later.replies } := by
  constructor
  · intro branch
    cases branch with
    | stopped other => cases step.symm.trans other; exact .inl rfl
    | covered _ member choice later => exact .inr ⟨_, member, _, _, choice, later, rfl⟩
    | continued other _ _ _ => cases step.symm.trans other
  · rintro (rfl | ⟨found, member, selected, later, choice, branch, rfl⟩)
    · exact .stopped step
    · exact .covered step member choice branch

/-- For a continuing step with no further execution ({lit}`others = []`, as for every statement that
does not consume a query), the chosen execution of a branch is the step's own. Proof sketch: the only
execution of the step is its own ({name}`RunStep.executions`). -/
theorem Sql.Branch.found_eq {clock index connection statement values actual next found}
    (_step : runScriptStep runContext clock index connection statement values = .continued actual next [])
    (member : found ∈ (RunStep.continued actual next []).executions) :
    found = { output := actual, next } := by
  simpa [RunStep.executions] using member

/-- For a continuing step, a proposed branch is exactly a chosen execution of the statement
({name}`RunStep.executions`), an allowed selected output of that execution, and a branch of the
continuation from the next connection of that execution and the next index. The selected output
prefixes that branch's trace. Proof sketch: invert the branch constructors. -/
theorem Sql.branch_continued_executions_iff {α : Type} {statement values} {rest : Reply → Sql α}
    {clock index connection actual next others} (step :
      runScriptStep runContext clock index connection statement values = .continued actual next others)
    (result : SqlRun α) : (.exec statement values rest : Sql α).Branch clock index connection result ↔
      ∃ found ∈ (RunStep.continued actual next others).executions, ∃ selected later,
        Reply.Allowed
            (runScriptPermits runContext clock index connection statement values) found.output
                selected ∧
        (rest selected).Branch clock (index + 1) found.next later ∧
        result = { later with outputs := found.output :: later.outputs, replies := selected :: later.replies } := by
  constructor
  · intro branch
    cases branch with
    | stopped other => cases step.symm.trans other
    | covered other _ _ _ => cases step.symm.trans other
    | continued other member choice later =>
      cases step.symm.trans other
      exact ⟨_, member, _, _, choice, later, rfl⟩
  · rintro ⟨found, member, selected, later, choice, branch, rfl⟩
    exact .continued step member choice branch

/-- For a continuing step, a proposed branch is exactly an allowed selected output followed
by a branch of its continuation from the actual next connection and index. The selected
output prefixes that branch's trace. A step with no further execution ({lit}`others = []`, as for every
statement that does not consume a query) has the step's own execution as its only one. When the
step's type shows this, {lit}`rfl` supplies the proof {lit}`single`. Proof sketch:
{name}`Sql.branch_continued_executions_iff` with the one execution of the step. -/
theorem Sql.branch_continued_iff {α : Type} {statement values} {rest : Reply → Sql α}
    {clock index connection actual next others} (step :
      runScriptStep runContext clock index connection statement values = .continued actual next others)
    (result : SqlRun α) (single : others = [] := by rfl) :
    (.exec statement values rest : Sql α).Branch clock index connection result ↔
      ∃ selected later, Reply.Allowed
          (runScriptPermits runContext clock index connection statement values) actual selected ∧
        (rest selected).Branch clock (index + 1) next later ∧
        result = { later with outputs := actual :: later.outputs, replies := selected :: later.replies } := by
  subst single
  rw [Sql.branch_continued_executions_iff step]
  simp [RunStep.executions]

/-- Every permitted branch preserves validity of the current database and any open
transaction snapshot, assuming both are valid initially under the pinned profile.
Proof sketch: induction on the branch uses the existing single-step validity theorem;
every execution of the step keeps validity ({name}`runScriptStep_valid`). -/
theorem Sql.Branch.valid {α : Type} {program : Sql α} {clock index connection result}
    (branch : program.Branch clock index connection result)
    (valid : connection.state.Holds (Database.Valid Profile.pinned)) :
    result.connection.state.Holds (Database.Valid Profile.pinned) := by
  induction branch with
  | pure => exact valid
  | stopped => exact valid
  | covered _ member _ _ ih =>
    exact ih (partialExecutions_valid runContext _ _ _ _ rfl valid _ member)
  | continued step member _ _ ih =>
    exact ih (runScriptStep_valid runContext _ _ _ _ rfl rfl valid _ (by rw [step]; exact member))

end Belay.Sqlite
