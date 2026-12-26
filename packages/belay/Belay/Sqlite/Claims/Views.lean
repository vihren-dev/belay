import Belay.Sqlite.Program.RunLaws

set_option doc.verso true

/-! Execution views describe how to project a program's output trace.
They can hide successful outputs while retaining errors, stops, and connection state. -/

namespace Belay.Sqlite

/-- An observation annotation for one exact program. Each step specifies whether to hide
its successful output, and supplies an annotation for every output-dependent continuation.
For an ordinary observation use {lit}`Sql.View.identity`; for a migration segment use
{lit}`Sql.View.quiet`. Compose segment witnesses with {lit}`Sql.View.bind`. -/
inductive Sql.View {α : Type} : Sql α → Type where
  /-- A pure return contributes no statement output to the observation. -/
  | pure (value : α) : View (.pure value)
  /-- Annotate one step and each possible continuation. Errors and stopping reasons remain
  observable even when the successful output is hidden. -/
  | exec {statement values rest} (hideSuccessful : Bool)
      (later : ∀ output, View (rest output)) : View (.exec statement values rest)

/-- Apply the same annotation to every step, including every result-dependent branch.
Use false to retain all outputs, or true to hide successful outputs of this segment. -/
def Sql.View.uniform {α : Type} (hideSuccessful : Bool) : (program : Sql α) → View program
  | .pure value => .pure value
  | .exec _ _ rest => .exec hideSuccessful fun output => uniform hideSuccessful (rest output)

/-- Observe every output of the program. For example, this is the default annotation for
application statements surrounding a migration. -/
def Sql.View.identity {α : Type} (program : Sql α) : View program := uniform false program

/-- Hide the successful statement outputs of this program when projecting its trace.
Errors, stops and the program's return value remain visible. This is an observation
descriptor; executing the original program still produces all its outputs. -/
def Sql.View.quiet {α : Type} (program : Sql α) : View program := uniform true program

/-- Annotate a bind with the first segment's view and a view for every returned value's
continuation. A stopped first segment never reaches the continuation. Use this to identify
a migration chosen from an earlier result without searching its output values. -/
def Sql.View.bind {α β : Type} {program : Sql α} (view : View program)
    (next : α → Sql β) (later : ∀ value, View (next value)) : View (program.bind next) :=
  match view with
  | .pure value => later value
  | .exec hideSuccessful rest => .exec hideSuccessful fun output => (rest output).bind next later

/-- Erase the annotation to its original program. Running this value uses the ordinary
interpreter, with the same values, outputs and complete connection state. -/
def Sql.View.erase {α : Type} {program : Sql α} (_view : View program) : Sql α := program

/-- For every annotation and starting clock, index and connection, interpreting its erased
program gives exactly the ordinary run. Proof sketch: erasure is the original program. -/
theorem Sql.View.erase_runFrom {α : Type} {program : Sql α} (view : View program)
    (clock : Option Model.Clock) (index : Nat) (connection : Model.Connection) :
    view.erase.runFrom clock index connection = program.runFrom clock index connection := rfl

/-- Project the descriptors in a recorded trace. Each concrete reply selects
the continuation for that execution, including when a query has several orders.
A stopped request has no reply. Keep any unmatched suffix unchanged. -/
def Sql.View.project {α : Type} {program : Sql α} (view : View program)
    (outputs : List Output) (replies : List Reply) : List Output :=
  match view, outputs, replies with
  | .pure _, outputs, _ => outputs
  | .exec _ _, [], _ => []
  | .exec _ _, outputs, [] => outputs
  | .exec hideSuccessful later, output :: rest, reply :: tail =>
    if output.endsRun then output :: rest
    else
      let projected := (later reply).project rest tail
      if hideSuccessful && !output.isError then projected else output :: projected

/-- Project the concrete replies observed by the program. Follow the
continuation selected by each reply, even when that reply is hidden.
An SQL error is always visible. -/
def Sql.View.projectReplies {α : Type} {program : Sql α} (view : View program)
    (replies : List Reply) : List Reply :=
  match view, replies with
  | .pure _, replies => replies
  | .exec _ _, [] => []
  | .exec hideSuccessful later, reply :: rest =>
    let projected := (later reply).projectReplies rest
    if hideSuccessful && !(reply matches .error _) then projected else reply :: projected

/-- The original optional return value with the projected trace. A returned value can itself
contain migration outputs; projection leaves that value unchanged. Final connection state
is omitted, so this observation alone does not justify replacing later SQL computations. -/
def Sql.View.observation {α : Type} {program : Sql α} (view : View program)
    (result : SqlRun α) : Option α × List Reply :=
  (result.value, view.projectReplies result.replies)

/-- Finish the original run, then replace only its newly observed trace with the projection.
The starting trace is retained. In particular, the next index counts every raw step,
including hidden outputs and a stopping step; later SQL keeps its actual clock assignment. -/
def Sql.View.finish {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) : ExecutionContext :=
  { state.finish result with
    outputs := state.outputs ++ view.project result.outputs result.replies
    replies := state.replies ++ view.projectReplies result.replies }

/-- The original optional return value and the reached context with projected replies.
The descriptor evidence in {name}`finish` is omitted from comparisons.
All connection fields, the clock and the raw next-statement index remain observable.
Use this observation when a comparison must retain effects that later SQL can inspect. -/
def Sql.View.fullObservation {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) : Option α × ExecutionContext :=
  (result.value, { view.finish state result with outputs := [] })

/-- The identity view keeps all descriptors for every program and both
trace lists. Proof sketch: each continuation keeps its suffix by induction. -/
theorem Sql.View.project_identity {α : Type} (program : Sql α) (outputs : List Output)
    (replies : List Reply) : (identity program).project outputs replies = outputs := by
  induction program generalizing outputs replies with
  | pure => rfl
  | exec statement values rest later =>
    cases outputs with
    | nil => rfl
    | cons output outputs =>
      cases replies with
      | nil => rfl
      | cons reply replies =>
        simp only [identity, uniform, project]
        split
        · rfl
        · simpa only [identity, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
            congrArg (output :: ·) (later reply outputs replies)

/-- The identity view keeps every reply list unchanged for every program.
Proof sketch: induction follows the continuation selected by each reply. -/
theorem Sql.View.projectReplies_identity {α : Type} (program : Sql α) (replies : List Reply) :
    (identity program).projectReplies replies = replies := by
  induction program generalizing replies with
  | pure => rfl
  | exec statement values rest later =>
    cases replies with
    | nil => rfl
    | cons reply replies =>
      simpa only [identity, uniform, projectReplies, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
        congrArg (reply :: ·) (later reply replies)

/-- For every view and trace, projecting retains exactly the same errors and stopping
outputs, in the same order. No execution assumption is needed. Proof sketch: each deleted
output is a successful continued output. Induction preserves the remaining suffix. -/
theorem Sql.View.project_failures {α : Type} {program : Sql α} (view : View program)
    (outputs : List Output) (replies : List Reply) :
    (view.project outputs replies).filter (fun output => output.isError || output.endsRun) =
      outputs.filter (fun output => output.isError || output.endsRun) := by
  induction view generalizing outputs replies with
  | pure => rfl
  | exec hideSuccessful later hypothesis =>
    cases outputs with
    | nil => rfl
    | cons output outputs =>
      cases replies with
      | nil => rfl
      | cons reply replies =>
        simp only [project]
        split
        · rfl
        · rename_i continued
          split
          · rename_i hidden
            have successful : output.isError = false := by
              cases failure : output.isError <;> simp_all
            simp [continued, successful, hypothesis reply outputs replies]
          · simp only [List.filter_cons]
            rw [hypothesis reply outputs replies]

/-- For every view and list of replies, projection preserves all SQL
errors in order. Proof sketch: each hidden reply is a success and the
continuation preserves the errors in the suffix by induction. -/
theorem Sql.View.projectReplies_errors {α : Type} {program : Sql α} (view : View program)
    (replies : List Reply) :
    (view.projectReplies replies).filter (fun reply => reply matches .error _) =
      replies.filter (fun reply => reply matches .error _) := by
  induction view generalizing replies with
  | pure => rfl
  | exec hideSuccessful later hypothesis =>
    cases replies with
    | nil => rfl
    | cons reply replies =>
      cases reply <;> cases hideSuccessful <;> simp [projectReplies, hypothesis]

/-- For every view and result, weak projection retains its optional return value exactly,
including any outputs stored in that value. Proof sketch: the first projection is unchanged. -/
theorem Sql.View.observation_value {α : Type} {program : Sql α} (view : View program)
    (result : SqlRun α) : (view.observation result).1 = result.value := rfl

/-- For every view and result, the full observation retains the original return value.
Proof sketch: the first projection is unchanged. -/
theorem Sql.View.fullObservation_value {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) :
    (view.fullObservation state result).1 = result.value := rfl

/-- For every view and run, the reached index advances by the complete raw trace length,
regardless of how many outputs are hidden. Proof sketch: finish changes only the trace. -/
theorem Sql.View.finish_index {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) :
    (view.finish state result).index = state.index + result.outputs.length := rfl

/-- For every view and run, projection retains the original statement-indexed clock.
Proof sketch: finish changes only the trace. -/
theorem Sql.View.finish_clock {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) :
    (view.finish state result).clock = state.clock := rfl

/-- For every view and run, projection retains the run's complete final connection,
including counters and transaction snapshots. Proof sketch: finish changes only the trace. -/
theorem Sql.View.finish_connection {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) :
    (view.finish state result).connection = result.connection := rfl

/-- For every view and run, the starting trace precedes the projected new trace unchanged.
Proof sketch: this is the trace field in the definition of finish. -/
theorem Sql.View.finish_outputs {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) :
    (view.finish state result).outputs = state.outputs ++ view.project result.outputs result.replies := rfl

/-- At every view and context, append the projected replies after the existing
ones. Proof sketch: this is the reply field in the definition of finish. -/
theorem Sql.View.finish_replies {α : Type} {program : Sql α} (view : View program)
    (state : ExecutionContext) (result : SqlRun α) :
    (view.finish state result).replies = state.replies ++ view.projectReplies result.replies := rfl

/-- For every program, context and run, the identity view gives the ordinary full reached
context. Proof sketch: the two identity laws reduce both trace fields. -/
theorem Sql.View.finish_identity {α : Type} (program : Sql α) (state : ExecutionContext)
    (result : SqlRun α) : (identity program).finish state result = state.finish result := by
  simp [finish, project_identity, projectReplies_identity, ExecutionContext.finish]

end Belay.Sqlite
