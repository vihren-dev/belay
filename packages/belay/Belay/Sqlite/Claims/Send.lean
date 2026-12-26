import Belay.Sqlite.Claims.FreshSuccess

set_option doc.verso true

/-! An invariant along the branches of a sent script (ADR 0017, S6). A script with an INSERT from a query
or a CREATE TABLE AS SELECT can reach different connections in different branches, so the connection of the model's run says nothing about
the other branches ({lit}`sendStatements_branch_shape`). A property that every execution of every step keeps
holds at the end of every branch that returns without an error. This is the way to state a fact about the
connection that a migration with such a statement reaches. -/

namespace Belay.Sqlite
open Belay.Sqlite Model

/-- For every list of statements and every property {lit}`Inv` of a position in the list and a connection:
if
* a branch of the sent statements returns a value and has only outputs that are no error and do not end the
  run ({name}`List.allOk`),
* the property holds at position 0 for the connection where the branch starts, and that connection is valid,
* and, for every position {lit}`n` in the list, every index and every connection where the property holds at
  {lit}`n` and the state holds {name}`SqlState.Holds` for {lean}`Database.Valid Profile.pinned`: the next
  connection of every {name}`Sql.Witnessed` execution of statement {lit}`n` with a nonerror output
  satisfies the property at {lit}`n + 1`. This includes covered orders of incomplete steps,

then the property holds at the length of the list for the connection where the branch ends. In plain words, a
fact that each step keeps, whichever of its executions the branch takes, holds at the end of every branch that
succeeds. The statement says nothing about a branch that stops or has an error output, and nothing about the
index or the counters (the step premise holds for every index). Proof sketch: induction on the statements. A
stopping step has no value. After a continuing step, the branch takes an execution
whose output is no error by the trace hypothesis. Both kinds of witness give a valid
next connection ({name}`runScriptStep_valid` and {name}`partialExecutions_valid`) and the rest of
the branch is a branch of the remaining statements ({name}`Sql.branch_map_iff`), to which the induction
hypothesis applies with the property shifted by one position. -/
theorem sendStatements_branch_invariant (statements : List (Syntax.Statement × List Value)) :
    ∀ (Inv : Nat → Connection → Prop) (clock : Option Clock) (index : Nat) (connection : Connection)
      (result : SqlRun (List Reply)),
      (sendStatements statements).Branch clock index connection result →
      result.value.isSome = true → result.outputs.allOk = true →
      connection.state.Holds (Database.Valid Profile.pinned) → Inv 0 connection →
      (∀ (n : Nat) (inList : n < statements.length) (index : Nat) (connection : Connection),
        connection.state.Holds (Database.Valid Profile.pinned) → Inv n connection →
        ∀ found, Sql.Witnessed clock index connection statements[n].1 statements[n].2 found →
          found.output.isError = false → Inv (n + 1) found.next) →
      Inv statements.length result.connection := by
  induction statements with
  | nil =>
    intro Inv clock index connection result branch _ _ _ start _
    obtain rfl := (Sql.branch_pure_iff _ _ _ _ _).mp branch
    exact start
  | cons head rest later =>
    rcases head with ⟨statement, values⟩
    intro Inv clock index connection result branch returned ok valid start advance
    change (Sql.exec statement values fun output => (sendStatements rest).map (output :: ·)).Branch _ _ _ _ at branch
    cases branch with
    | stopped => contradiction
    | @continued _ _ _ _ _ _ _ _ _ found _ _ step member _ tailBranch
    | @covered _ _ _ _ _ _ _ found _ _ step member _ tailBranch =>
      obtain ⟨first, firstBranch, rfl⟩ := (Sql.branch_map_iff _ _ _ _ _ _).mp tailBranch
      simp only [List.allOk, ResponseStatus.ok, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at ok
      have noError : found.output.isError = false := ok.1.1
      have witnessed : Sql.Witnessed clock index connection statement values found := by
        first | exact .inl ⟨_, _, _, step, member⟩ | exact .inr member
      have reached := advance 0 (Nat.succ_pos _) index connection valid start found witnessed noError
      have foundValid : found.next.state.Holds (Database.Valid Profile.pinned) := by
        rcases witnessed with ⟨_, _, _, continued, mem⟩ | mem
        · exact runScriptStep_valid runContext clock index statement values rfl rfl valid found
            (by rw [continued]; exact mem)
        · exact partialExecutions_valid _ _ _ _ _ rfl valid _ mem
      exact later (fun n => Inv (n + 1)) clock (index + 1) found.next first firstBranch
        (by simpa using returned) ok.2 foundValid reached
        (fun n inList index' connection' valid' holds found' member' noError' =>
          advance (n + 1) (Nat.succ_lt_succ inList) index' connection' valid' holds found'
            member' noError')

/-! Success of a sent script along a property of its steps (ADR 0017, S6). An INSERT from a query or
a CREATE TABLE AS SELECT can have several executions. Success covers all of them ({lit}`Sql.SucceedsFrom`).
This module shows that a script succeeds when, at every position, the property holds for the connection and the
step continues, and every execution of the step has no error output and satisfies the property at the next
position. It is the success counterpart of {lit}`sendStatements_branch_invariant`. -/

/-- For every condition on outputs and the two ways to state it for one output: the conditions of
{name}`Sql.ExecutionSucceeds` for two continuations that agree on every output are equivalent. Proof sketch: unfold
and split on the output. -/
theorem Sql.executionSucceeds_congr {permits : Bags.Ranked (List Value) → Prop}
    {first second : Reply → Prop}
    (same : ∀ seen, first seen ↔ second seen) (output : Output) :
    Sql.ExecutionSucceeds permits first output ↔ Sql.ExecutionSucceeds permits second output := by
  rw [show first = second from funext fun r => propext (same r)]

/-- For every list of statements and every property {lit}`Inv` of a position in the list and a connection: the
sent statements succeed from a connection that is valid and has the property at position 0 if, for every position
{lit}`n` in the list, every index and every valid connection where the property holds at {lit}`n`:
* the step of statement {lit}`n` continues, and
* every execution of the step has no error output and its next connection has the property at {lit}`n + 1`.

In plain words, success follows from a property that each step keeps together with the fact that each step
continues without an error, in all of its executions. The hypothesis is about every index and every connection with
the property, so it holds for the connection of every branch. Proof sketch: induction on the statements. The
outputs of a continuation do not matter ({name}`Sql.succeedsFrom_map`), so the condition of
{name}`Sql.ExecutionSucceeds` reduces to the absence of an error and the success of the rest from the next
connection, which is valid ({name}`runScriptStep_valid`) and has the property shifted by one. -/
theorem sendStatements_succeedsFrom (statements : List (Syntax.Statement × List Value)) :
    ∀ (Inv : Nat → Connection → Prop) (clock : Option Clock) (index : Nat) (connection : Connection),
      connection.state.Holds (Database.Valid Profile.pinned) → Inv 0 connection →
      (∀ (n : Nat) (inList : n < statements.length) (index : Nat) (connection : Connection),
        connection.state.Holds (Database.Valid Profile.pinned) → Inv n connection →
        ∃ output next others, runScriptStep runContext clock index connection statements[n].1 statements[n].2 =
          .continued output next others ∧ ∀ found ∈ (RunStep.continued output next others).executions,
          found.output.isError = false ∧ Inv (n + 1) found.next) →
      (sendStatements statements).SucceedsFrom clock index connection := by
  induction statements with
  | nil => intro Inv clock index connection _ _ _; exact True.intro
  | cons head rest later =>
    rcases head with ⟨statement, values⟩
    intro Inv clock index connection valid start advance
    obtain ⟨output, next, others, shown, all⟩ := advance 0 (Nat.succ_pos _) index connection valid start
    have step : runScriptStep runContext clock index connection statement values = .continued output next others :=
      shown
    simp only [sendStatements, Sql.SucceedsFrom, step]
    intro found member
    obtain ⟨noError, reached⟩ := all found member
    have foundValid := runScriptStep_valid (profile := Profile.pinned) runContext clock index statement values rfl rfl
      valid found (by rw [step]; exact member)
    have tail : ∀ seen, ((sendStatements rest).map (seen :: ·)).SucceedsFrom clock (index + 1) found.next :=
      fun seen => (Sql.succeedsFrom_map _ _ _ _ _).mpr
        (later (fun n => Inv (n + 1)) clock (index + 1) found.next foundValid reached
          (fun n inList index' connection' valid' holds' => advance (n + 1) (Nat.succ_lt_succ inList) index'
            connection' valid' holds'))
    exact ⟨noError, (Reply.checked_iff _ _ _ (Reply.continued_sample step found member)).mpr
      fun r _ => tail r⟩

/-! The send of one statement through a kind rule (statement rule pilot). A kind rule of the model, such as
{lit}`runScriptStep_createTable_eq`, gives the step of every statement that resolves to its kind as an equation
{lit}`runScriptStep … = result`. The theorem {lit}`Sql.check_send_of_rule` of this module turns such an equation into
the check of a program that sends the statement. It does not depend on the kind: the cases of {lit}`result` carry
all that is special to the kind, and a proof, or {lit}`sql_run`, reads them by a case split on {lit}`result`. -/

/-- At every valid next connection, the postcondition holds for every
allowed concrete reply. Keep the raw descriptor in the diagnostic trace. -/
def Sql.SendReached (permits : Bags.Ranked (List Value) → Prop)
    (post : List Reply → ExecutionContext → Prop) (ctx : ExecutionContext) (output : Output)
    (next : Connection) (others : List StatementExecution) : Prop :=
  ∀ found ∈ (RunStep.continued output next others).executions,
    found.next.state.Holds (Database.Valid Profile.pinned) →
      ∀ selected, Reply.Allowed permits found.output selected →
        post [selected] (ctx.next found.output selected found.next)

/-- The bridge from a kind rule to the check of a send. For every context, statement, values, post and step
{lit}`result`: the program that sends the one statement checks the post at the context when all of these hold.
- {lit}`rule`: the step of the statement at the context is {lit}`result`. A kind rule gives this equation.
- {lit}`valid`: the state of the connection of the context holds {name}`SqlState.Holds` for
  {lean}`Database.Valid Profile.pinned`: its database is valid, and, when the state has the snapshot of an open
  transaction, the snapshot is valid too.
- {lit}`modeled`: {lit}`result` continues ({name}`RunStep.continues`).
- {lit}`reached`: every continuing case of {lit}`result` ({name}`RunStep.Continuing`) meets
  {name}`Sql.SendReached` for the predicate {name}`runScriptPermits` of the step, the post and the
  context.
The theorem has no premise about the kind of the statement, and it does not assume one execution or an output
that is not a choice. Proof sketch: {name}`Sql.check_exec` with the rule; {lit}`modeled` excludes a step that ends,
and {name}`runScriptStep_valid` gives the validity of each next connection that {lit}`reached` asks
for.
-/
theorem Sql.check_send_of_rule {ctx : ExecutionContext} {statement : Syntax.Statement} {values : List Value}
    {post : List Reply → ExecutionContext → Prop} {result : RunStep}
    (rule : runScriptStep runContext ctx.clock ctx.index ctx.connection statement values = result)
    (valid : ctx.connection.state.Holds (Database.Valid Profile.pinned))
    (modeled : result.continues = true)
    (reached : result.Continuing (Sql.SendReached
      (runScriptPermits runContext ctx.clock ctx.index ctx.connection statement values) post ctx)) :
    (send ⟨[(statement, values)]⟩).check post ctx := by
  have kept := runScriptStep_valid (profile := Profile.pinned) runContext ctx.clock ctx.index statement values rfl rfl
    valid
  unfold send
  simp only [sendStatements]
  rw [Sql.check_exec, rule]
  rw [rule] at kept
  cases result with
  | ended reason => simp [RunStep.continues] at modeled
  | continued output next others =>
    intro found member
    apply (Reply.checked_iff _ _ _ (Reply.continued_sample rule found member)).mpr
    intro reply allowed
    simpa [Sql.map, Sql.check_pure] using reached found member (kept found member) reply allowed

/-- A continuing step meets the send rule when each valid execution meets
the postcondition for each permitted reply. Proof sketch: unfold the rule. -/
theorem Sql.sendReached_each {permits : Bags.Ranked (List Value) → Prop}
    {post : List Reply → ExecutionContext → Prop} {ctx : ExecutionContext}
    {output : Output} {next : Connection} {others : List StatementExecution}
    (holds : ∀ execution ∈ (RunStep.continued output next others).executions,
      execution.next.state.Holds (Database.Valid Profile.pinned) →
      ∀ selected, Reply.Allowed permits execution.output selected →
        post [selected] (ctx.next execution.output selected execution.next)) :
    (RunStep.continued output next others).Continuing (Sql.SendReached permits post ctx) := by
  exact holds

/-- For a single execution of a completion or an error, the post holds
for its one reply. For a ranked result it must hold for every arrangement.
Proof sketch: reduce singleton membership and inspect the descriptor. -/
theorem Sql.sendReached_single {permits : Bags.Ranked (List Value) → Prop}
    {post : List Reply → ExecutionContext → Prop} {ctx : ExecutionContext}
    {output : Output} {next : Connection} (plain : ∀ results, output ≠ .oneOf results)
    (holds : next.state.Holds (Database.Valid Profile.pinned) → Reply.Checked permits
        (fun reply => post [reply] (ctx.next output reply next)) output)
    (listed : ∀ result, output ≠ .permitted result := by intro _ same; cases same) :
    (RunStep.continued output next []).Continuing (Sql.SendReached permits post ctx) := by
  intro found member valid
  simp only [RunStep.executions, List.mem_singleton] at member
  subst member
  have checked := holds valid
  cases output with
  | oneOf results => exact absurd rfl (plain results)
  | permitted result => exact absurd rfl (listed result)
  | unmodeled _ => contradiction
  | done _ | rows _ | error _ => exact (Reply.checked_iff _ _ _ ⟨_, rfl⟩).mp checked

/-- For every admitted database and environment: the connection of the fresh start satisfies the validity
condition that the step rules ask of the connection of their context. In plain words, a run that starts from
an admitted database starts valid, and it has no open transaction. Proof sketch: the database of the start is
the admitted database; the start has no snapshot. -/
theorem ExecutionContext.initial_holds_valid (db : Database) (env : Env) :
    (ExecutionContext.initial db env).connection.state.Holds (Database.Valid Profile.pinned) :=
  ⟨db.valid, fun _ same => by simp [ExecutionContext.initial, Database.Raw.connection] at same⟩

open Belay.Sqlite Model

/-- For every successfully resolved script and every branch of its sent statements
from a valid connection with the starting resolution state, if the branch returns
and all its outputs succeed, its ending resolution state is the resolver's final
state. The rows, counters and order of query results can differ between branches.
Proof sketch: use the prefix state as the indexed branch invariant. Resolution at
each prefix gives the next state, and every successful execution reaches it. -/
theorem sendStatements_branch_resolveState {statements : List (Syntax.Statement × List Value)}
    {initial final : ResolveState} {resolved : List Resolved.Statement} {clock : Option Clock} {index : Nat}
    {c : Connection} {result : SqlRun (List Reply)}
    (checked : resolveFrom runContext 0 initial (statements.map Prod.fst) = .ok (resolved, final))
    (start : c.resolveState = initial) (valid : c.state.Holds (Database.Valid Profile.pinned))
    (branch : (sendStatements statements).Branch clock index c result)
    (returned : result.value.isSome = true) (ok : result.outputs.allOk = true) :
    result.connection.resolveState = final := by
  have reached := sendStatements_branch_invariant statements
    (fun n connection => connection.resolveState = initial.atPrefix resolved n)
    clock index c result branch returned ok valid start (by
      intro n bound i conn _ same execution witnessed good
      have atStmt : (statements.map Prod.fst)[n]? = some statements[n].1 := by simp [bound]
      obtain ⟨r, _, resolution⟩ := resolveFrom_atPrefix checked atStmt
      rw [← same] at resolution
      rcases witnessed with ⟨_, _, _, step, member⟩ | member
      · exact runScriptStep_resolveState resolution step member good
      · exact (partialExecutions_frame resolution member good).1)
  obtain ⟨ended, length⟩ := resolveFrom_final checked
  rw [List.length_map] at length
  simpa [ResolveState.atPrefix, ← length, ended] using reached

/-- For every resolved script whose table check gives a final position, every
returning branch with successful outputs from a valid connection with the starting
schema preserves the original table at that position. The table can move through a
DROP. Its definition and rows are equal on both sides. Proof sketch: carry the
schema prefix and the table frame together through the branch. The final computed
position selects the table from the invariant. -/
theorem sendStatements_branch_keepsTable {statements : List (Syntax.Statement × List Value)}
    {initial final : ResolveState} {resolved : List Resolved.Statement} {clock : Option Clock} {index : Nat}
    {c : Connection} {result : SqlRun (List Reply)} {position destination : Nat} {table : Table}
    (checked : resolveFrom runContext 0 initial (statements.map Prod.fst) = .ok (resolved, final))
    (kept : initial.tablePosition resolved statements.length position = some destination)
    (start : c.resolveState = initial) (valid : c.state.Holds (Database.Valid Profile.pinned))
    (present : c.state.database.table position = some table)
    (branch : (sendStatements statements).Branch clock index c result)
    (returned : result.value.isSome = true) (ok : result.outputs.allOk = true) :
    result.connection.state.database.table destination = some table := by
  have reached := sendStatements_branch_invariant statements
    (fun n conn => conn.resolveState = initial.atPrefix resolved n ∧
      initial.TableAtPrefix resolved n position table conn.state.database)
    clock index c result branch returned ok valid ⟨start, ResolveState.tableAtPrefix_zero present⟩ (by
      intro n bound i conn _ held execution witnessed good
      have atStmt : (statements.map Prod.fst)[n]? = some statements[n].1 := by simp [bound]
      obtain ⟨r, atR, resolution⟩ := resolveFrom_atPrefix checked atStmt
      rw [← held.1] at resolution
      rcases witnessed with ⟨_, _, _, step, member⟩ | member
      · exact ⟨runScriptStep_resolveState resolution step member good,
          runScriptStep_tableAtPrefix checked atStmt held.1 held.2 step member good⟩
      · obtain ⟨same, keep⟩ := partialExecutions_frame resolution member good
        refine ⟨same, fun p check => ?_⟩
        rw [ResolveState.tablePosition_succ atR] at check
        obtain ⟨old, previous, moved⟩ := Option.bind_eq_some_iff.mp check
        rw [← held.1] at moved
        exact keep _ _ _ moved (held.2 old previous))
  exact reached.2 destination kept

end Belay.Sqlite
