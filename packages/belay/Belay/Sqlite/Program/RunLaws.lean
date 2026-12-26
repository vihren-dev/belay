import Belay.Sqlite.Program.Monad

set_option doc.verso true

/-! The laws of the runs of programs ({lit}`ProgramRun.lean`): the run of {lit}`send s` is the
model's run of script {lit}`s`, with the same outputs and connection, so the laws of the runs of
scripts ({lit}`RunLaws.lean`) hold for {lit}`db.run s`; and a clock does not change a run in
which no statement reads it ({lit}`Sql.runFrom_env`). -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- The result of the program {name}`send` from the model's run of its script: the same outputs
and connection, and the value {lit}`some` of the outputs, or none when the run ended
({name}`ScriptRun.ended`). -/
def SqlRun.ofScript (run : ScriptRun) : SqlRun (List Reply) :=
  { toScriptRun := run, replies := run.outputs.filterMap Reply.sample?, value := if run.ended then none else some (run.outputs.filterMap Reply.sample?) }

/-- For every run of a script, the outputs and the connection of {name}`SqlRun.ofScript` of it
are those of the run. Proof sketch: by the definition. -/
@[simp] theorem SqlRun.ofScript_toScriptRun (run : ScriptRun) : (SqlRun.ofScript run).toScriptRun = run := rfl

/-- For every function, program, optional clock, index and connection: the run of the program
with the function applied to its value ({name}`Sql.map`) has the outputs and the connection of
the run of the program, and its value is the function applied to the value of that run. Proof
sketch: induction on the program; {name}`Sql.map` changes only the value of
{name}`Sql.pure`, and each statement takes the same step in both runs. -/
theorem Sql.runFrom_map {α β : Type} (function : α → β) (program : Sql α) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      (program.map function).runFrom clock index connection =
        { (program.runFrom clock index connection) with
          value := (program.runFrom clock index connection).value.map function } := by
  induction program with
  | pure value => intro clock index connection; rfl
  | exec statement values rest later =>
    intro clock index connection
    simp only [Sql.map, Sql.runFrom]
    split
    · rfl
    · split
      · rfl
      · rw [later]

/-- For every optional clock, index, connection and statements with values: the run of the
program that sends the statements ({name}`sendStatements`) is the model's run of the statements
({name}`Belay.Sqlite.Model.runScriptFrom`, {name}`SqlRun.ofScript`): the same outputs and
connection, and the value {lit}`some` of the outputs when the run did not end. Proof sketch:
induction on the statements; both runs take the same step for each statement, and the output
of a step that continues does not end a run
({name}`Belay.Sqlite.Model.runScriptStep_continued`). -/
theorem Sql.runFrom_send (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection) (statements : List (Syntax.Statement × List Value)),
      (sendStatements statements).runFrom clock index connection =
        SqlRun.ofScript (runScriptFrom runContext clock index connection statements)
  | _, _, [] => rfl
  | index, connection, (statement, values) :: rest => by
    simp only [sendStatements, Sql.runFrom, runScriptFrom]
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason => simp [SqlRun.ofScript, ScriptRun.ended, Output.endsRun, Reply.sample?]
    | continued output next others =>
      obtain ⟨reply, hs⟩ := Reply.continued_sample step {output, next := next} List.mem_cons_self
      change Reply.sample? output = some reply at hs
      simp only [hs]
      simp only [Sql.runFrom_map, Sql.runFrom_send clock (index + 1) next rest, SqlRun.ofScript]
      have quiet := (runScriptStep_continued step).2
      cases ended : (runScriptFrom runContext clock (index + 1) next rest).ended <;>
        simp_all [ScriptRun.ended]

/-- For every database, script and environment, the final database of the model's script
run is valid under the pinned profile. Proof sketch: the general model run theorem for all complete
executions starts from the valid database and an idle transaction, and the model's own run is one
of them ({name}`runScriptFrom_mem_runScriptAllFrom`). -/
theorem Script.run_database_valid (script : Script) (db : Database) (env : Env) :
    (runScriptFrom runContext env.clock 0 (db.raw.connection env.counters) script.statements).connection.state.database.Valid
      Profile.pinned :=
  (runScriptAllFrom_valid (profile := Profile.pinned) runContext env.clock 0
    (connection := db.raw.connection env.counters) script.statements rfl rfl
    ⟨db.valid, fun _ same => by simp [Database.Raw.connection] at same⟩ _
    (runScriptFrom_mem_runScriptAllFrom runContext env.clock 0 _ script.statements)).1

/-- For every database, script and environment, the public script run bundles the model's
script result with its validity proof, preserving every field. Proof sketch:
{name}`Sql.runFrom_send` identifies the results. Proof irrelevance identifies the proofs. -/
theorem Database.run_script (db : Database) (script : Script) (env : Env) :
    db.run script env = Run.ofValid db
      (SqlRun.ofScript (runScriptFrom runContext env.clock 0 (db.raw.connection env.counters) script.statements))
      (Script.run_database_valid script db env)
      ((send script).firstPermits env.clock 0 (db.raw.connection env.counters)) := by
  unfold Database.run Sql.run
  simp only [show Runnable.toSql script = sendStatements script.statements from rfl,
      Sql.runFrom_send, send]

/-- For every database and script, its public default run bundles the model's default run
with its validity proof. Proof sketch: apply {name}`Database.run_script`
in the default environment. -/
theorem Database.run_script_default (db : Database) (script : Script) :
    db.run script = Run.ofValid db (SqlRun.ofScript (db.raw.run script))
      (Script.run_database_valid script db Env.default)
      ((send script).firstPermits none 0 db.raw.connection) :=
  Database.run_script db script Env.default

/-- For every program, database and environment, the public run's outputs are exactly the
model run's outputs. Proof sketch: the proof-bearing wrapper preserves the output field. -/
theorem Sql.run_outputs {α : Type} (program : Sql α) (db : Database) (env : Env) :
    (program.run db env).outputs =
      (program.runFrom env.clock 0 (db.raw.connection env.counters)).outputs := rfl

/-- For every program, optional clock, index and connection: if no output of the run without a
clock is {name}`Output.unmodeled` with the reason {name}`clockUnmodeled`, the run with the clock
is the run without a clock. Proof sketch: induction on the program; each step is the step
without a clock ({name}`Belay.Sqlite.Model.runScriptStep_of_ne_clockUnmodeled`), because a step
that ends with {name}`clockUnmodeled` gives that output. -/
theorem Sql.runFrom_env {α : Type} (program : Sql α) (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection),
      Output.unmodeled clockUnmodeled ∉ (program.runFrom none index connection).outputs →
        program.runFrom clock index connection = program.runFrom none index connection := by
  induction program with
  | pure value => intro index connection _; rfl
  | exec statement values rest later =>
    intro index connection clockFree
    have same : runScriptStep runContext clock index connection statement values =
        runScriptStep runContext none index connection statement values := by
      apply runScriptStep_of_ne_clockUnmodeled
      intro ended
      simp [Sql.runFrom, ended] at clockFree
    simp only [Sql.runFrom, same] at clockFree ⊢
    split
    · rfl
    · rename_i output next others step
      obtain ⟨reply, hs⟩ := Reply.continued_sample step {output, next} List.mem_cons_self
      change Reply.sample? output = some reply at hs
      simp only [step, hs] at clockFree
      simp only [hs]
      rw [later reply (index + 1) next (fun found => clockFree (List.mem_cons_of_mem _ found))]

open Belay.Sqlite.Model

/-- Compose a program result with the next run. A result without a value keeps its outputs
and connection and skips the next run. A result with a value passes that value and its
connection to the next run, and prefixes its outputs to the next run's outputs. Use this
operation to state composition without losing transaction state or counters. -/
def SqlRun.andThen {α β : Type} (first : SqlRun α) (next : α → Connection → SqlRun β) : SqlRun β :=
  match first.value with
  | none => { first with value := none }
  | some value =>
    let later := next value first.connection
    { later with outputs := first.outputs ++ later.outputs, replies := first.replies ++ later.replies }

/-- For every program, continuation, clock, starting index and connection, running their
bind first runs the program. If that run has no value, execution stops there. Otherwise the
continuation runs on that value and the exact connection left by the program, at the starting
index plus the number of outputs already produced. The outputs concatenate.
Proof sketch: induction on the program. Both runs take the same first step; a continuing step
adds one output and advances the index by one, and an ending step skips the continuation. -/
theorem Sql.runFrom_bind {α β : Type} (program : Sql α) (next : α → Sql β) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      (program.bind next).runFrom clock index connection =
        (program.runFrom clock index connection).andThen fun value state =>
          (next value).runFrom clock (index + (program.runFrom clock index connection).outputs.length) state := by
  induction program with
  | pure value => intro clock index connection; simp [Sql.bind, Sql.runFrom, SqlRun.andThen]
  | exec statement values rest later =>
    intro clock index connection
    simp only [Sql.bind, Sql.runFrom]
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason => rfl
    | continued output state others =>
      obtain ⟨reply, hs⟩ := Reply.continued_sample step {output, next := state} List.mem_cons_self
      change Reply.sample? output = some reply at hs
      simp only [hs]
      simp only [later, SqlRun.andThen]
      cases result : (Sql.runFrom clock (index + 1) state (rest reply)).value <;>
        simp [Nat.add_assoc, Nat.add_comm]

/-- For all scripts, clocks, indices and connections, sending a concatenated script runs
the first script, then sends the second on its exact final connection at the next statement
index. A stopped first run skips the second. The returned value concatenates both scripts'
outputs, as does the run's output list. Proof sketch: {name}`send_append` and
{name}`Sql.runFrom_bind`. -/
theorem Sql.runFrom_send_append (first second : Script) (clock : Option Clock)
    (index : Nat) (connection : Connection) :
    (send (first ++ second)).runFrom clock index connection =
      ((send first).runFrom clock index connection).andThen fun before state =>
        ((send second).map (before ++ ·)).runFrom clock
          (index + ((send first).runFrom clock index connection).outputs.length) state := by
  rw [send_append]
  change ((send first).bind (fun before =>
    (send second).bind (fun after => .pure (before ++ after)))).runFrom clock index connection = _
  simp only [Sql.bind_pure_map]
  exact Sql.runFrom_bind (send first) (fun before => (send second).map (before ++ ·)) clock index connection

/-! How the surface's runs compose ({lit}`Run.lean`). Running is an action of the monoid of
scripts: {lit}`Script.runOn_append` and {lit}`Database.Raw.run_append` state the run of
{lit}`p ++ q` over the state of the connection, and {lit}`Script.run_append` states the guide's
form over {lit}`(db.run p).db`, for a {lit}`p` that ends outside a transaction, leaves foreign
keys off as it found them, and has no {lit}`Output.unmodeled`. -/

/-- For every connection and all scripts {lit}`p` and {lit}`q`: the run of {lit}`p ++ q` on the
connection is the run of {lit}`p`, then ({name}`ScriptRun.andThen`) the run of {lit}`q` on the
connection that {lit}`p` left. When the run of {lit}`p` ends with {name}`Output.unmodeled`, it is
the run of {lit}`p` alone. Proof sketch: the model's
{name}`Belay.Sqlite.Model.runScriptFrom_append_constant`, for a run without a clock. -/
theorem Script.runOn_append (connection : Connection) (p q : Script) :
    (p ++ q).runOn connection = (p.runOn connection).andThen (q.runOn ·) :=
  Belay.Sqlite.Model.runScriptFrom_append_constant runContext none 0 connection p.statements q.statements
    (fun _ none => nomatch none)

/-- For every plain database and all scripts {lit}`p` and {lit}`q`: the run of {lit}`p ++ q` is the
run of {lit}`p`, then ({name}`ScriptRun.andThen`) the run of {lit}`q` on the connection that
{lit}`p` left: with its database, a transaction that {lit}`p` began and did not end, and its
setting of {lit}`PRAGMA foreign_keys`. When the run of {lit}`p` ends with
{name}`Output.unmodeled`, it is the run of {lit}`p` alone. Proof sketch:
{name}`Script.runOn_append` on the idle connection. -/
theorem Database.Raw.run_append (raw : Database.Raw) (p q : Script) :
    raw.run (p ++ q) = (raw.run p).andThen (q.runOn ·) :=
  Script.runOn_append raw.connection p q

/-- For every connection: if no transaction is open, foreign keys and recursive triggers are
off, and the clock is 0 at every position, the idle connection to its database
({name}`Database.Raw.connection`), which knows no counter, is the connection with fewer known
counters ({name}`Belay.Sqlite.Model.Connection.LessKnown`). Proof sketch: split the connection
into its database, snapshot, clock and settings; the hypotheses fix all of them except the
database and the counters, and the idle connection knows no counter. -/
theorem Connection.lessKnown_idle {connection : Connection} (outside : connection.state.snapshot = none)
    (setting : connection.foreignKeys = false) (recursive : connection.recursiveTriggers = false)
    (clock : connection.state.clock = fun _ => 0) :
    (Database.Raw.connection connection.state.database).LessKnown connection := by
  rcases connection with ⟨⟨database, snapshot, clockOf, counters⟩, foreignKeys, recursiveTriggers⟩
  simp_all [Database.Raw.connection, Belay.Sqlite.Model.Connection.LessKnown,
    Belay.Sqlite.Model.SqlState.LessKnown, Belay.Sqlite.Model.Counters.LessKnown]

/-- The guide's form of {lit}`run_append`. For every database and all scripts {lit}`p` and
{lit}`q`: if the run of {lit}`p` ends with no open transaction, with foreign keys and recursive
triggers off as at the start of a run, and with no output {name}`Output.unmodeled` ({name}`Output.endsRun`),
and the run of {lit}`q` on the database that the run of {lit}`p` gives has no such output either,
then the outputs of the run of {lit}`p ++ q` are the outputs of the run of {lit}`p`, then the
outputs of the run of {lit}`q` on that database. The second condition is needed because the run
of {lit}`q` starts on a connection that knows no counter, while the run in {lit}`p ++ q` starts on
the connection that {lit}`p` left: a statement of {lit}`q` that reads a counter ends the first run
and not the second. Proof sketch: the first run leaves a connection related to an idle connection on its
resulting database. The later run has no unknown-counter output, so the counter comparison
theorem identifies its outputs on both connections. The model's script concatenation law
then gives the output append equation. -/
theorem Script.run_append (db : Database) (p q : Script) (outside : (db.run p).transaction = none)
    (setting : (db.run p).foreignKeys = false) (recursive : (db.run p).recursiveTriggers = false)
    (modeled : ∀ output ∈ (db.run p).outputs, output.endsRun = false)
    (modeledLater : ∀ output ∈ ((db.run p).db.run q).outputs, output.endsRun = false) :
    (db.run (p ++ q)).outputs = (db.run p).outputs ++ ((db.run p).db.run q).outputs := by
  simp only [Database.run_script_default, Run.ofValid, SqlRun.ofScript_toScriptRun]
    at outside setting recursive modeled modeledLater ⊢
  have quiet : (db.raw.run p).ended = false := by
    simpa [ScriptRun.ended] using modeled
  have idle := Connection.lessKnown_idle outside setting recursive
    ((Belay.Sqlite.Model.runScriptFrom_clock runContext none 0 db.raw.connection p.statements).trans rfl)
  have noUnknown : ∀ output ∈ (Script.runOn (Database.Raw.connection
      (Script.runOn db.raw.connection p).connection.state.database) q).outputs,
      output.endsAtUnknownCounter = false := by
    intro output member
    cases ends : output.endsAtUnknownCounter
    · rfl
    · have endsRun := Belay.Sqlite.Model.Output.endsRun_of_endsAtUnknownCounter ends
      rw [modeledLater output member] at endsRun
      exact absurd endsRun (by decide)
  have same := Belay.Sqlite.Model.runScriptFrom_counters runContext none q.statements 0 idle noUnknown
  simp only [Database.Raw.run_append, ScriptRun.andThen, quiet, Bool.false_eq_true, ite_false]
  simpa only [Database.Raw.run, Script.runOn] using
    congrArg ((db.raw.run p).outputs ++ ·) same.1.symm

open Model

/-- Inputs and accumulated observations for a program proof. For a fresh surface run,
use {lit}`ExecutionContext.initial`; keep this whole context when composing programs. -/
structure ExecutionContext where
  /-- The statement-indexed clock shared by all steps; none permits no clock reads. -/
  clock : Option Clock
  /-- The index of the next statement, including steps before this program. -/
  index : Nat
  /-- The full connection, including counters, settings and any transaction snapshot. -/
  connection : Connection
  /-- Outputs before this program; use the empty list for a fresh run. -/
  outputs : List Output := []
  /-- Concrete replies delivered so far, in request order. -/
  replies : List Reply := []

/-- The database visible to this connection has the catalog of the given schema database.
Use this premise for a read after a write, including inside a transaction. -/
def ExecutionContext.HasCatalog (state : ExecutionContext) (schema : Database) : Prop :=
  state.connection.state.database.catalog = schema.catalog

/-- Append a complete run to a proof context. A stopping step counts as an executed step;
the existing clock is preserved. This operation does not execute SQL. -/
def ExecutionContext.finish {α : Type} (state : ExecutionContext) (result : SqlRun α) : ExecutionContext :=
  { state with
    index := state.index + result.outputs.length,
    connection := result.connection, outputs := state.outputs ++ result.outputs,
    replies := state.replies ++ result.replies }

/-- Advance by one chosen output and the actual next connection. Use this context for
that output's continuation; it retains the original clock and every earlier output. -/
def ExecutionContext.next (state : ExecutionContext) (output : Output) (reply : Reply) (connection : Connection) : ExecutionContext :=
  { state with
    index := state.index + 1, connection, outputs := state.outputs ++ [output],
    replies := state.replies ++ [reply] }

/-- For every chosen output and later result, finishing their prefixed result equals
advancing once and then finishing the later result. Proof sketch: append and addition laws. -/
theorem ExecutionContext.finish_prepend {α : Type} (state : ExecutionContext) (output : Output)
    (reply : Reply) (connection : Connection) (result : SqlRun α) :
    state.finish { result with outputs := output :: result.outputs, replies := reply :: result.replies } =
      (state.next output reply connection).finish result := by
  simp [ExecutionContext.finish, ExecutionContext.next, List.append_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The proof context of a fresh surface run: the supplied environment, index zero,
a new connection to the bundled database, and an empty output trace. -/
def ExecutionContext.initial (db : Database) (env : Env) : ExecutionContext :=
  ⟨env.clock, 0, db.raw.connection env.counters, [], []⟩

/-- For every prefix result and every following result, finishing their
concatenated result equals finishing them in sequence. The clock is unchanged.
Proof sketch: list append and natural-number addition are associative. -/
theorem ExecutionContext.finish_append {α β : Type} (state : ExecutionContext)
    (first : SqlRun α) (second : SqlRun β) :
    state.finish { second with outputs := first.outputs ++ second.outputs, replies := first.replies ++ second.replies } =
      (state.finish first).finish second := by
  simp [ExecutionContext.finish, List.length_append, List.append_assoc, Nat.add_assoc]

end Belay.Sqlite
