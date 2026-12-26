import Belay.Sqlite.Program.Monad

set_option doc.verso true

/-! Run a program that can use private tables, including across calls.
The connection carries both images and one transaction boundary. -/

namespace Belay.Sqlite

/-- An execution of a program on a connection with MAIN and TEMP.
Use the returned connection for the next call. -/
structure SessionRun (α : Type) extends Model.SchemaRun where
  /-- Concrete replies delivered to the program, in order. -/
  replies : List Reply := []
  /-- The program result, absent if a model restriction ended the run. -/
  value : Option α

/-- Send statements on the same connection, sampling one concrete reply at each step.
For example, a program can inspect a row from MAIN and save a value in a private table.
Use {lit}`(send script).runSession connection` for replies and a script value.
{name}`Script.runSession` returns the raw model evidence for a script.
The optional index counts previous statements for a caller-supplied clock. -/
def Sql.runSession {α : Type} (program : Sql α) (connection : SchemaConnection)
    (clock : Option Clock := none) (index : Nat := 0) : SessionRun α :=
  match program with
  | .pure value => { outputs := [], connection, value := some value }
  | .exec statement parameters rest =>
    match connection.attempts runContext clock index statement parameters with
    | .error reason => { outputs := [.unmodeled reason], connection, value := none }
    | .ok [] => { outputs := [.unmodeled Model.unmodeledHere], connection, value := none }
    | .ok (.error reason :: _) => { outputs := [.unmodeled reason], connection, value := none }
    | .ok (.ok first :: _) =>
      match Reply.sample? first.output with
      | none => { outputs := [first.output], connection := first.next, value := none }
      | some reply =>
        let later := (rest reply).runSession first.next clock (index + 1)
        { later with outputs := first.output :: later.outputs, replies := reply :: later.replies }

/-- The extra results of a predicate descriptor at the start of a schema step.
Use the same program, clock, counters and scan frame as {name}`Model.SchemaPlan.execute`.
The frame can read both MAIN and TEMP even when the target is MAIN. -/
def planPermits (plan : Model.SchemaPlan) (connection : SchemaConnection) (clock : Option Clock)
    (index : Nat) (parameters : List Value) (result : Model.Bags.Ranked (List Value)) : Prop :=
  let images := connection.state.database
  let meaning : Option Prop := do
    let target ← connection.focus plan.slot
    let statement ← (plan.program images).toOption
    let value ← Model.statementClock clock index statement
    guard (target.state.counters.firstUnknown statement.counterReads).isNone
    let frame ← (Model.scanFrame plan.inputs images target.state.database).toOption
    return statement.MeaningPermits value target.state.counters parameters frame result
  meaning.getD False

/-- Extra results of a predicate descriptor for one statement on this connection.
A preparation failure has no extra results. -/
def sessionPermits (connection : SchemaConnection) (clock : Option Clock) (index : Nat)
    (statement : Model.Syntax.Statement) (parameters : List Value) :
    Model.Bags.Ranked (List Value) → Prop :=
  match connection.prepare runContext statement with
  | .error _ => fun _ => False
  | .ok plan => planPermits plan connection clock index parameters

/-- A permitted session run. Each step selects both the reply and the successor
from the same execution. If {name}`Model.SchemaConnection.attempts`
fails or returns no attempts, stop on the original connection. Otherwise
choose one attempt. An error stops on the original connection while
a success supplies its own successor for the continuation. -/
def Sql.SessionBranch {α : Type} (program : Sql α) (connection : SchemaConnection)
    (clock : Option Clock) (index : Nat) (result : SessionRun α) : Prop :=
  match program with
  | .pure value => result = { outputs := [], connection, value := some value }
  | .exec statement parameters rest =>
    match connection.attempts runContext clock index statement parameters with
    | .error reason => result = { outputs := [.unmodeled reason], connection, value := none }
    | .ok [] => result = { outputs := [.unmodeled Model.unmodeledHere], connection, value := none }
    | .ok (first :: others) =>
      ∃ attempt ∈ first :: others,
        match attempt with
        | .error reason => result = { outputs := [.unmodeled reason], connection, value := none }
        | .ok step =>
          match Reply.sample? step.output with
          | none => result = { outputs := [step.output], connection := step.next, value := none }
          | some _ => ∃ reply, Reply.Allowed (sessionPermits connection clock index statement parameters)
              step.output reply ∧ ∃ later, (rest reply).SessionBranch step.next clock (index + 1) later ∧
                result = { later with outputs := step.output :: later.outputs, replies := reply :: later.replies }

/-- Every sampled session run is a permitted branch.
Proof sketch: select the first execution at each step. Its sample is permitted
for any predicate, and the induction hypothesis applies on its successor. -/
theorem Sql.SessionBranch.actual {α : Type} (program : Sql α) (connection : SchemaConnection)
    (clock : Option Clock) (index : Nat) :
    program.SessionBranch connection clock index (program.runSession connection clock index) := by
  induction program generalizing connection index with
  | pure _ => rfl
  | exec statement parameters rest ih =>
    rw [SessionBranch, runSession]
    cases connection.attempts runContext clock index statement parameters with
    | error _ => rfl
    | ok results =>
      cases results with
      | nil => rfl
      | cons first tail =>
        refine ⟨first, List.mem_cons_self, ?_⟩
        cases first with
        | error => rfl
        | ok first =>
          dsimp only
          cases sample : Reply.sample? first.output with
          | none => rfl
          | some reply => exact ⟨reply, Reply.sample_allowed _ _ sample, _, ih reply first.next _, rfl⟩

/-- Every visible and saved database of a connection is valid under
the pinned profile. For example, this holds for a fresh pair of databases. -/
abbrev SessionValid (connection : SchemaConnection) : Prop :=
  Model.SchemaConnection.Holds (Model.Database.Valid Profile.pinned) connection

/-- An explicit pair starts a valid session. Proof sketch: each visible
image supplies its own proof, and no transaction is open. -/
theorem Database.withTemp_valid (main temp : Database) (counters : Counters) :
    SessionValid (main.withTemp temp counters) := by
  constructor
  · intro slot image member
    cases slot with
    | main => simp [withTemp] at member; subst image; exact main.valid
    | temp => simp [withTemp] at member; subst image; exact temp.valid
    | attached i => cases member
  · intro saved found
    cases found

/-- Every permitted branch preserves validity of the visible and saved databases.
Proof sketch: induct on the program. A restriction keeps the connection. For any
chosen execution, {name}`Model.SchemaConnection.attempt_valid` supplies the invariant
for the continuation selected by its reply. -/
theorem Sql.SessionBranch.valid {α : Type} {program : Sql α} {connection : SchemaConnection}
    {clock : Option Clock} {index : Nat} {result : SessionRun α}
    (branch : program.SessionBranch connection clock index result)
    (start : SessionValid connection) : SessionValid result.connection := by
  induction program generalizing connection index result with
  | pure _ => rw [SessionBranch] at branch; subst result; exact start
  | exec statement params rest ih =>
    rw [SessionBranch] at branch
    cases found : connection.attempts runContext clock index statement params with
    | error _ => simp only [found] at branch; subst result; exact start
    | ok results =>
      cases results with
      | nil => simp only [found] at branch; subst result; exact start
      | cons first tail =>
        simp only [found] at branch
        obtain ⟨step, member, continued⟩ := branch
        cases step with
        | error => simp only at continued; subst result; exact start
        | ok step =>
          have nextValid := Model.SchemaConnection.attempt_valid rfl start found step member
          dsimp only at continued
          split at continued
          · subst result
            exact nextValid
          · obtain ⟨reply, _, later, path, rfl⟩ := continued
            exact ih reply (result := later) path nextValid

/-- The sampled run preserves session validity.
Proof sketch: apply {name}`Sql.SessionBranch.valid` to {name}`Sql.SessionBranch.actual`. -/
theorem Sql.runSession_valid {α : Type} (program : Sql α) (clock : Option Clock) :
    ∀ index connection, SessionValid connection →
      SessionValid (program.runSession connection clock index).connection :=
  fun index connection => (Sql.SessionBranch.actual program connection clock index).valid

/-- The visible MAIN image, including changes in an open transaction. -/
def SessionRun.visibleMain {α : Type} (run : SessionRun α) : Database.Raw :=
  run.connection.state.database.main

/-- The private image for the connection that executed the program. -/
def SessionRun.visibleTemp {α : Type} (run : SessionRun α) : Database.Raw :=
  run.connection.state.database.temp

/-- The MAIN image visible to a new reader outside this transaction. -/
def SessionRun.committedMain {α : Type} (run : SessionRun α) : Database.Raw :=
  (run.connection.state.snapshot.getD run.connection.state.database).main

end Belay.Sqlite
