import BelaySqliteDomain
import Belay.Sqlite.Program.Interaction
import Belay.Sqlite.Program.Script
import Lean.Elab.Tactic.Basic

set_option doc.verso true

/-! Translate the shared {name}`Belay.Sqlite.Sql` program to the reference
interaction and run scripts. Each continuation sees a single concrete reply.
The SQLite domain owns the syntax and its composition laws. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

namespace Sql

/-- Interpret the host syntax as a core program. Only a concrete reply
can reach the next command. -/
def program {α : Type} : Sql α → Belay.Core.Program Interaction.Command α
  | .pure a => .done a
  | .exec statement values k => .ask (.issue ⟨statement, values⟩) fun reply => (k reply).program

/-- For every host program and continuation, translation to the core
preserves sequencing. Proof sketch: induction on the host syntax. In the
request case apply the induction hypothesis to each possible reply. -/
theorem program_bind {α β : Type} (p : Sql α) (k : α → Sql β) :
    (p.bind k).program = p.program.bind fun x => (k x).program := by
  induction p with
  | pure => rfl
  | exec statement values rest ih =>
    simp only [Sql.bind, program, Belay.Core.Program.bind, ih]

end Sql

/-- {lit}`send s`: the program that sends each statement of script {lit}`s` in order, with its
values; its value is the outputs of the statements. Its run is the run of the script
({lit}`Sql.runFrom_send`). For example, {lit}`send (sql r"SELECT 1")` gives
{lean}`[Reply.rows [[.integer 1]]]`. -/
def send (script : Script) : Sql (List Reply) := sendStatements script.statements

/-- A script on its own line in a {lit}`do` block is sent ({name}`send`), and its value is
dropped. -/
instance : Coe Script (Sql PUnit) := ⟨fun script => (send script).map fun _ => ⟨⟩⟩

/-- For all scripts, sending their concatenation equals sending the first script and then
the second, with their output lists concatenated. Proof sketch: {name}`sendStatements_append`
applied to the statements of the two scripts. -/
theorem send_append (first second : Script) :
    send (first ++ second) = (do
      let before ← send first
      let after ← send second
      pure (before ++ after)) :=
  sendStatements_append first.statements second.statements

end Belay.Sqlite

/-! The runs of programs and scripts on a database (ADR 0017, D1 and D3; ADR 0022, D5, amended):
{lit}`Sql.run p db` sends each statement of program {lit}`p` as one statement of the model's
run, at the next index, on the connection that the earlier statements left, and gives the
statement's output to the rest of the program. A statement whose output is
{lit}`Output.unmodeled` ends the program. The validity theorem
for the run supplies the proof of the {lit}`Database` that it gives. {lit}`db.run`
takes a program or a script; a script is the program {lit}`send s`. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- What the model's run of a program reached:
the outputs and the connection, as for a script, and the program's value, which is none when the
run ended with {name}`Output.unmodeled`. -/
structure SqlRun (α : Type) extends ScriptRun where
  /-- Concrete replies delivered to the host. A stopped request has no reply. -/
  replies : List Reply := []
  /-- The program's value, or none when a statement ended the run. -/
  value : Option α

/-- Run the program from a zero-based index on the connection, with an optional clock: each
statement runs as one step of the model's run ({name}`Belay.Sqlite.Model.runScriptStep`); its
output goes to the rest of the program, which runs from the next index on the connection after
the statement. A statement that ends the run gives {name}`Output.unmodeled` with the reason, and
the rest of the program does not run. -/
def Sql.runFrom {α : Type} (clock : Option Clock) (index : Nat) (connection : Connection) : Sql α → SqlRun α
  | .pure value => { outputs := [], connection, value := some value }
  | .exec statement values rest =>
    match runScriptStep runContext clock index connection statement values with
    | .ended reason => { outputs := [.unmodeled reason], connection, value := none }
    | .continued output next _ =>
      match Reply.sample? output with
      | none => { outputs := [output], connection := next, value := none }
      | some reply =>
        let later := (rest reply).runFrom clock (index + 1) next
        { later with outputs := output :: later.outputs, replies := reply :: later.replies }

/-- For every program, clock, index and connection: if the state of the connection satisfies
{name}`Belay.Sqlite.Model.SqlState.Holds` for {name}`Database.Valid` under the pinned profile (its database, and
its snapshot when a transaction is open), the state of the connection at the end of
{name}`Sql.runFrom` satisfies it. It holds for every program of the surface, whatever its statements: the
validity proof of the final database follows from a valid start. Proof sketch: induction
over the program; a statement that ends the run keeps the connection, and a statement that continues is
one step of the model's run, which keeps the database valid
({name}`Belay.Sqlite.Model.runScriptStep_valid`, for the context {name}`runContext`, in execution mode with the
limits of the pinned profile). -/
theorem Sql.runFrom_valid {α : Type} (clock : Option Clock) (program : Sql α) :
    ∀ (index : Nat) {connection : Connection}, connection.state.Holds (Database.Valid Profile.pinned) →
      (program.runFrom clock index connection).connection.state.Holds (Database.Valid Profile.pinned) := by
  induction program with
  | pure value => exact fun _ _ holds => holds
  | exec statement values rest hypothesis =>
    intro index connection holds
    unfold Sql.runFrom
    have step := fun output next others (found : runScriptStep runContext clock index connection statement values =
        .continued output next others) =>
      runScriptStep_valid (profile := Profile.pinned) runContext clock index statement values rfl rfl holds
        { output, next } (by rw [found]; simp [RunStep.executions])
    cases found : runScriptStep runContext clock index connection statement values with
    | ended reason => exact holds
    | continued output next others =>
      have valid := step output next others found
      dsimp only
      cases Reply.sample? output with
      | none => exact valid
      | some reply => exact hypothesis reply (index + 1) valid

/-- For every program, database and environment: the database of the connection at the end of the run of
{lit}`Sql.run` is valid under the pinned profile. This proof supplies the final bundled database.
Proof sketch:
{name}`Sql.runFrom_valid` from the idle connection, whose database is the valid database. -/
theorem Sql.runFrom_database_valid {α : Type} (program : Sql α) (db : Database) (env : Env) :
    (program.runFrom env.clock 0 (db.raw.connection env.counters)).connection.state.database.Valid Profile.pinned :=
  (Sql.runFrom_valid env.clock program 0 ⟨db.valid, fun _ same => by simp [Database.Raw.connection] at same⟩).1

/-- The result of a run of a program. -/
structure Run (α : Type) where
  /-- The program's value: none when a statement ended the run with {name}`Output.unmodeled`. -/
  value : Option α
  /-- One output for each statement that ran, in order; the last is {name}`Output.unmodeled`
  when the run ended early. -/
  outputs : List Output
  /-- The canonical ranked results that the first statement permits at the starting connection,
  clock and index. Each executed statement contributes one output in order. Thus a claim on a
  run with one {name}`Output.permitted` output reads the predicate of that same statement. -/
  permits : Bags.Ranked (List Value) → Prop
  /-- The valid database that the connection sees at the end. -/
  db : Database
  /-- The database at the start of the run. -/
  start : Database
  /-- The database at {lit}`BEGIN` of a transaction that is open at the end, or
  {lean}`(none : Option Database.Raw)` when no transaction is open. -/
  transaction : Option Database.Raw
  /-- Whether {lit}`PRAGMA foreign_keys` is on at the end. -/
  foreignKeys : Bool
  /-- Whether {lit}`PRAGMA recursive_triggers` is on at the end. -/
  recursiveTriggers : Bool

/-- The extra results of the first statement, from the supplied starting connection and clock
at the given index. A pure program has no statement, so it admits no extra result. -/
def Sql.firstPermits {α : Type} (program : Sql α) (clock : Option Clock) (index : Nat)
    (connection : Connection) : Bags.Ranked (List Value) → Prop :=
  match program with
  | .pure _ => fun _ => False
  | .exec statement parameters _ => runScriptPermits runContext clock index connection
      statement parameters

/-- Bundle a model run using the proof that its final database is valid. The supplied
predicate becomes {name}`Run.permits`. Pass {name}`Sql.firstPermits` for the program at its
starting clock, index and connection. -/
def Run.ofValid {α : Type} (start : Database) (result : SqlRun α)
    (valid : result.connection.state.database.Valid Profile.pinned)
    (permits : Bags.Ranked (List Value) → Prop) : Run α :=
  { value := result.value, outputs := result.outputs, permits, db := ⟨_, valid⟩, start,
    transaction := result.connection.state.snapshot, foreignKeys := result.connection.foreignKeys,
    recursiveTriggers := result.connection.recursiveTriggers }

/-- Run the program on the database in the environment, from the idle connection to the
database, from the counters of the environment. The run carries the final validity proof from
{name}`Sql.runFrom_database_valid`. Use
{name}`Env.default` when no statement reads the clock or an unset counter. -/
def Sql.run {α : Type} (program : Sql α) (db : Database) (env : Env := Env.default) : Run α :=
  Run.ofValid db (program.runFrom env.clock 0 (db.raw.connection env.counters))
    (Sql.runFrom_database_valid program db env)
    (program.firstPermits env.clock 0 (db.raw.connection env.counters))

/-- The things that {lit}`db.run` runs: a program of type {lit}`Sql α` itself (the default
instance, so that a {lit}`do` block is a program), and a script, which is the program
{name}`send` of it. -/
class Runnable (σ : Type) (α : outParam Type) where
  /-- The program of the thing. -/
  toSql : σ → Sql α

/-- A program is the program that {lit}`db.run` runs. -/
@[default_instance] instance {α : Type} : Runnable (Sql α) α := ⟨id⟩

/-- A script is the program that sends its statements ({name}`send`). -/
instance : Runnable Script (List Reply) := ⟨send⟩

/-- Run the program or the script on the database in the environment ({name}`Sql.run`), with
the database first, so that a {lit}`do` block needs no parentheses: {lit}`db.run do ...`.
For example, an UPDATE that changes one row, then a query, give the outputs
{lit}`[done 1, rows [[1, 10]]]`. -/
def Database.run {σ α : Type} [Runnable σ α] (db : Database) (program : σ) (env : Env := Env.default) : Run α :=
  (Runnable.toSql program).run db env

/-- Run the script on the database up to and including its first statement that fails
({name}`Output.isError`), as {lit}`sqlite3_exec` does: the run of the statements before the
first error and of the failed statement, or of the whole script without an error. -/
def Script.runUntilError (script : Script) (db : Database) : Run (List Reply) :=
  match (db.run script).outputs.findIdx? Output.isError with
  | some position => db.run (⟨script.statements.take (position + 1)⟩ : Script)
  | none => db.run script

/-! The programs that read the result of one statement (ADR 0017, D1, the row of S3):
{lit}`query s` gives the rows of the statement of script {lit}`s` or its error code, and
{lit}`single s` gives its only value. Each one takes a script of exactly one statement of any
form, so that {lit}`INSERT ... RETURNING` gives its rows; the argument {lit}`one` checks it where
the script is written. {lit}`List.allOk` tells whether outputs have no error. -/

open Lean Elab Tactic

/-- Two results of {lit}`query`, or of any {lit}`Except`, are equal when both are errors with equal
errors or both are values with equal values. So {lit}`decide` compares the value of a run of
{lit}`query` with an expected value. -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error first, .error second =>
    if same : first = second then isTrue (same ▸ rfl) else isFalse fun equal => same (Except.error.inj equal)
  | .ok first, .ok second =>
    if same : first = second then isTrue (same ▸ rfl) else isFalse fun equal => same (Except.ok.inj equal)
  | .error _, .ok _ => isFalse nofun
  | .ok _, .error _ => isFalse nofun

end Belay.Sqlite
