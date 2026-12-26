import Belay.Sqlite.Program.EnvironmentLaws
import Belay.Sqlite.Claims.FreshExecution

set_option doc.verso true

/-! Compare the last outputs of two SQL scripts through their execution branches. -/

namespace Belay.Sqlite

/-- The permitted final replies of a script. A stopped branch gives
{lit}`none`. A returning branch gives {lit}`some none` for an empty script
or {lit}`some (some reply)` for the final reply. Earlier replies are hidden. -/
def Script.lastOutputProfile (s : Script) (start : ExecutionContext) : Option (Option Reply) → Prop :=
  observationProfile ((send s).Branch start.clock start.index start.connection)
    (fun run => if run.value.isSome then some run.replies.getLast? else none)

/-- For every database with the given catalog and every complete
environment, the scripts admit exactly the same final observations
from a fresh connection. Each reply includes the ordered row list,
completion count or error code. A stop differs from an empty script.
Earlier errors can precede another reply.
Use {name}`Script.lastOutputProfile` for a supplied context. -/
def Script.SameLastOn (a b : Script) (catalog : Database) : Prop :=
  ∀ db : Database, db.HasCatalog catalog → ∀ env : Env, env.Complete →
    a.lastOutputProfile (ExecutionContext.initial db env) = b.lastOutputProfile (ExecutionContext.initial db env)

namespace LastOutput

/-- Compare the last outputs of two sequences of scripts on all databases with one catalog.
For example, {lit}`deleteScript; bigScript ~ referenceScript on shop` runs the DELETE before
the query. Use {name}`Script.SameLastOn` directly for already composed scripts. -/
scoped syntax:20 (name := sameLastSyntax) term:21 (";" term:21)* " ~ " term:21 (";" term:21)* " on " term:21 : term
macro_rules
  | `($a:term $[; $left:term]* ~ $b:term $[; $right:term]* on $schema:term) => do
    let l ← left.foldlM (fun x y => `($x ++ $y)) a
    let r ← right.foldlM (fun x y => `($x ++ $y)) b
    `(Script.SameLastOn $l $r $schema)

end LastOutput

/-- A plan maps a starting database and environment to the set of
last observations. Use {name}`Script.lastOutputProfile` for their meaning. -/
abbrev LastOutputPlan := Database → Env → Option (Option Reply) → Prop

/-- For every database with the given catalog and every complete environment,
the plan gives exactly the permitted last observations at a fresh connection. -/
def LastOutputPlan.Correct (plan : LastOutputPlan) (script : Script) (catalog : Database) : Prop :=
  ∀ db : Database, db.HasCatalog catalog → ∀ env : Env, env.Complete →
    script.lastOutputProfile (.initial db env) = plan db env

/-- If both plans satisfy {name}`LastOutputPlan.Correct` on one catalog, {name}`Script.SameLastOn`
holds exactly when the plans agree for every database with that catalog and every complete
environment. Proof sketch: substitute
the two certificates at the same database and environment in each direction. -/
theorem LastOutputPlan.sameLastOn_iff {p q : LastOutputPlan} {a b : Script} {catalog : Database}
    (left : p.Correct a catalog) (right : q.Correct b catalog) :
    a.SameLastOn b catalog ↔ ∀ db : Database, db.HasCatalog catalog → ∀ env : Env, env.Complete →
      p db env = q db env := by
  unfold Script.SameLastOn
  constructor <;> intro same db schema env complete
  · rw [← left db schema env complete, ← right db schema env complete]
    exact same db schema env complete
  · rw [left db schema env complete, right db schema env complete]
    exact same db schema env complete

open Model

/-- For every script branch that returns with the specified descriptor,
its last reply satisfies the final step's predicate. Every other reply
allowed there can replace it on another branch.
Proof sketch: split off the last request. Keep the same prefix and final
execution, and change only the choice passed to the pure continuation. -/
private theorem last_choice {statements : List (Syntax.Statement × List Value)}
    {clock index connection} {run : SqlRun (List Reply)} {out : Output}
    (branch : (sendStatements statements).Branch clock index connection run)
    (returned : run.value.isSome = true) (last : run.outputs.getLast? = some out) :
    ∃ permits, (∃ reply, run.replies.getLast? = some reply ∧ Reply.Allowed permits out reply) ∧
      ∀ reply, Reply.Allowed permits out reply →
        ∃ other, (sendStatements statements).Branch clock index connection other ∧
          other.value.isSome = true ∧ other.replies.getLast? = some reply := by
  have reversed := statements.reverse_reverse
  generalize statements.reverse = rev at reversed
  cases rev with
  | nil =>
    simp at reversed
    subst statements
    obtain rfl := (Sql.branch_pure_iff _ _ _ _ _).mp branch
    contradiction
  | cons entry items =>
    simp only [List.reverse_cons] at reversed
    subst statements
    rcases entry with ⟨stmt, params⟩
    rw [sendStatements_append] at branch ⊢
    let finish := fun xs : List Reply => Sql.exec stmt params fun reply => Sql.pure (xs ++ [reply])
    obtain ⟨first, prior, rest⟩ := (Sql.branch_bind_iff _ finish _ _ _ _).mp branch
    cases hv : first.value with
    | none => simp [hv] at rest; subst run; contradiction
    | some xs =>
      simp only [hv] at rest
      obtain ⟨tail, tailBranch, rfl⟩ := rest
      change (Sql.exec stmt params fun reply => Sql.pure (xs ++ [reply])).Branch _ _ _ _ at tailBranch
      cases tailBranch with
      | stopped => contradiction
      | @continued _ _ _ _ _ _ _ _ _ found selected result step member choice pureBranch =>
        cases pureBranch
        simp at last
        subst out
        refine ⟨_, ⟨selected, by simp, choice⟩, ?_⟩
        intro reply ok
        have later : (finish xs).Branch clock (index + first.outputs.length) first.connection
            { outputs := [found.output], replies := [reply], connection := found.next,
              value := some (xs ++ [reply]) } :=
          .continued (rest := fun picked => Sql.pure (xs ++ [picked]))
            step member ok (.pure _ _ _ _)
        exact ⟨_, prior.bind_return hv finish later, rfl, by simp⟩
      | @covered _ _ _ _ _ _ _ found selected result step member choice pureBranch =>
        cases pureBranch
        simp at last
        subst out
        refine ⟨_, ⟨selected, by simp, choice⟩, ?_⟩
        intro reply ok
        have later : (finish xs).Branch clock (index + first.outputs.length) first.connection
            { outputs := [found.output], replies := [reply], connection := found.next,
              value := some (xs ++ [reply]) } :=
          .covered (rest := fun picked => Sql.pure (xs ++ [picked]))
            step member ok (.pure _ _ _ _)
        exact ⟨_, prior.bind_return hv finish later, rfl, by simp⟩

/-- A plan using a listed descriptor permits each of its concrete replies.
Every observation describes a returned run with a final reply. -/
def LastOutputPlan.listed (out : Output) (observed : Option (Option Reply)) : Prop :=
  ∃ reply, Reply.Allowed (fun _ => False) out reply ∧ some (some reply) = observed

/-- At a fresh connection, if every branch of a script returns with the same
listed descriptor, its last replies are exactly the replies of that descriptor.
A predicate descriptor requires the query meaning and is excluded here.
Proof sketch: every branch satisfies the check. Conversely, use the sample
branch as a witness and vary the last reply with the same prefix. -/
theorem Script.lastOutputProfile_of_check (p : Script) (db : Database) (env : Env) (out : Output)
    (listed : ∀ r, out ≠ .permitted r)
    (h : (send p).check (fun _ final => final.outputs.getLast? = some out) (.initial db env)) :
    p.lastOutputProfile (.initial db env) = LastOutputPlan.listed out := by
  let s := ExecutionContext.initial db env
  have every (run : SqlRun (List Reply)) (branch : (send p).Branch s.clock s.index s.connection run) :
      run.value.isSome = true ∧ run.outputs.getLast? = some out := by
    have h' := h _ branch
    cases val : run.value <;> simp [val, ExecutionContext.finish, ExecutionContext.initial] at h' ⊢
    exact h'
  have independent (permits : Bags.Ranked (List Value) → Prop) (reply : Reply) :
      Reply.Allowed permits out reply ↔ Reply.Allowed (fun _ => False) out reply := by
    cases out <;> cases reply <;> first | exact Iff.rfl | exact absurd rfl (listed _)
  funext observed
  apply propext
  constructor
  · rintro ⟨run, branch, rfl⟩
    obtain ⟨ok, last⟩ := every run branch
    obtain ⟨permits, ⟨reply, receives, allowed⟩, _⟩ := last_choice branch ok last
    exact ⟨reply, (independent permits reply).mp allowed, by simp [ok, receives]⟩
  · rintro ⟨reply, allowed, rfl⟩
    have actual := Sql.Branch.actual (send p) s.clock s.index s.connection
    obtain ⟨ok, last⟩ := every _ actual
    obtain ⟨permits, _, choose⟩ := last_choice actual ok last
    obtain ⟨run, branch, returned, receives⟩ := choose reply ((independent permits reply).mpr allowed)
    exact ⟨run, branch, by simp [returned, receives]⟩

/-- At a fresh connection, if both sends always return the same listed
descriptor, their last-reply profiles agree.
Proof sketch: both profiles allow exactly its replies. -/
theorem Script.lastOutputProfile_eq_of_check (a b : Script) (db : Database) (env : Env) (out : Output)
    (listed : ∀ r, out ≠ .permitted r)
    (left : (send a).check (fun _ final => final.outputs.getLast? = some out) (ExecutionContext.initial db env))
    (right : (send b).check (fun _ final => final.outputs.getLast? = some out) (ExecutionContext.initial db env)) :
    a.lastOutputProfile (ExecutionContext.initial db env) = b.lastOutputProfile (ExecutionContext.initial db env) := by
  exact (a.lastOutputProfile_of_check db env out listed left).trans
    (b.lastOutputProfile_of_check db env out listed right).symm

end Belay.Sqlite

/-! Laws that change one result claim of a run ({name}`Belay.Sqlite.Run.returnsResult`) into
another: a claim on each list that a ranked result permits ({name}`Belay.Sqlite.Run.returnsLists`)
gives the claim on the sample rows ({name}`Belay.Sqlite.Model.sampleRows`), and a
claim on each row of the bag ({name}`Belay.Sqlite.Run.returnsRows`) is a claim on each row of
each permitted list. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every run and property {lit}`P` of a list of rows: if each list of rows that a result of
the run permits has {lit}`P` ({name}`Run.returnsLists`), then the run returns a result whose rows
in the order of its sample ({name}`sampleRows`) have {lit}`P`. Proof sketch: the sample is a list that the result
permits ({name}`arrange_sampleRows`). -/
theorem Run.returnsLists.sample {α : Type} {run : Run α} {property : List (List Value) → Prop}
    (holds : run.returnsLists property) : run.returnsResult fun result => property (sampleRows result) :=
  holds.mono fun result each => each _ (arrange_sampleRows result)

/-- For every run and property {lit}`P` of a row: the run returns a result in which each row of
the bag of its rows has {lit}`P` ({name}`Run.returnsRows`) exactly when it returns a result in
which each row of each list that the result permits has {lit}`P` ({name}`Run.returnsLists`).
Proof sketch: a list that a result permits has the rows of its bag
({name}`Bags.Ranked.mem_toBag_of_arrange`), and each row of the bag is in some such list
({name}`Bags.Ranked.exists_arrange_of_mem_toBag`). -/
theorem Run.returnsRows_iff_returnsLists {α : Type} (run : Run α) (property : List Value → Prop) :
    run.returnsRows property ↔ run.returnsLists fun rows => ∀ row ∈ rows, property row := by
  constructor
  · intro holds
    exact holds.mono fun _ each _ arranged row inRows =>
      each row (((Bags.Ranked.mem_toBag_of_arrange arranged row).1).mpr inRows)
  · intro holds
    refine holds.mono fun _ each row inBag => ?_
    obtain ⟨rows, arranged, inRows⟩ := Bags.Ranked.exists_arrange_of_mem_toBag inBag
    exact each rows arranged row inRows

/-! The successful-result and error observations of the run of one statement (ADR 0027, D2): the
run of {lit}`query s` or of the script {lit}`s` itself, for a script of one statement, returns a
result or an error exactly when the output of the step of that statement does. -/

/-- For every script of one statement, database, environment and property {lit}`Q`: the run of the
program {name}`query` of the script returns a result with {lit}`Q` ({name}`Run.returnsResult`) exactly
when the output of the step of the statement on the new connection returns one. The step reads the
clock and the counters of the environment. Proof sketch: a step that ends the run gives the value
none; one that continues gives its output as the one output. -/
theorem Run.query_returnsResult_iff {script : Script} (one : script.statements.length = 1) (db : Database) (env : Env)
    (property : Bags.Ranked (List Value) → Prop) :
    (db.run (query script one) env).returnsResult property ↔
      (runScriptStep runContext env.clock 0 (db.raw.connection env.counters)
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2).output.returnsResult
          (runScriptPermits runContext env.clock 0 (db.raw.connection env.counters)
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2) property := by
  change ((query script one).run db env).returnsResult property ↔ _
  unfold Sql.run Run.ofValid query
  generalize script.statements[0]'(by rw [one]; exact Nat.one_pos) = entry
  obtain ⟨statement, values⟩ := entry
  cases step : runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement values with
  | ended reason => simp [Run.returnsResult, Sql.runFrom, step, RunStep.output, Output.returnsResult]
  | continued actual next others =>
    obtain ⟨reply, hs⟩ := Reply.continued_sample step {output := actual, next} List.mem_cons_self
    change Reply.sample? actual = some reply at hs
    simp [Run.returnsResult, Sql.runFrom, Sql.firstPermits, step, hs, RunStep.output]

/-- For every script of one statement, database, environment and property {lit}`E` of a result code:
the run of the program {name}`query` of the script returns an error with {lit}`E`
({name}`Run.returnsError`) exactly when the output of the step of the statement on the new connection
is such an error. Proof sketch: as {name}`Run.query_returnsResult_iff`. -/
theorem Run.query_returnsError_iff {script : Script} (one : script.statements.length = 1) (db : Database) (env : Env)
    (property : Nat → Prop) :
    (db.run (query script one) env).returnsError property ↔
      (runScriptStep runContext env.clock 0 (db.raw.connection env.counters)
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2).output.returnsError property := by
  change ((query script one).run db env).returnsError property ↔ _
  unfold Sql.run Run.ofValid query
  generalize script.statements[0]'(by rw [one]; exact Nat.one_pos) = entry
  obtain ⟨statement, values⟩ := entry
  cases step : runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement values with
  | ended reason => simp [Run.returnsError, Sql.runFrom, step, RunStep.output, Output.returnsError]
  | continued actual next others =>
    obtain ⟨reply, hs⟩ := Reply.continued_sample step {output := actual, next} List.mem_cons_self
    change Reply.sample? actual = some reply at hs
    simp [Run.returnsError, Sql.runFrom, step, hs, RunStep.output]

/-- For every script of one statement, database, environment and property {lit}`Q` of a result: the
run of the script ({name}`send`) returns a result with {lit}`Q` exactly when the output of the step of
the statement on the new connection returns one. Proof sketch: the run of {name}`send` is the model's
run of the statements ({name}`Sql.runFrom_send`); a step that ends the run gives the value none. -/
theorem Run.send_returnsResult_iff {script : Script} (one : script.statements.length = 1) (db : Database) (env : Env)
    (property : Bags.Ranked (List Value) → Prop) :
    (db.run script env).returnsResult property ↔
      (runScriptStep runContext env.clock 0 (db.raw.connection env.counters)
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2).output.returnsResult
          (runScriptPermits runContext env.clock 0 (db.raw.connection env.counters)
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2) property := by
  obtain ⟨⟨statement, values⟩, same⟩ := List.length_eq_one_iff.mp one
  obtain rfl : script = ⟨[(statement, values)]⟩ := by cases script; simp_all
  change ((send ⟨[(statement, values)]⟩).run db env).returnsResult property ↔ _
  rw [Run.returnsResult_iff]
  simp only [Sql.run, Run.ofValid, send, Sql.runFrom_send, List.getElem_cons_zero]
  cases step : runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement values with
  | ended reason =>
    simp [SqlRun.ofScript, runScriptFrom, step, ScriptRun.ended, Output.endsRun, RunStep.output,
      Output.returnsResult]
  | continued actual next others =>
    have ends := (runScriptStep_continued step).2
    simp [SqlRun.ofScript, runScriptFrom, step, ScriptRun.ended, ends,
        RunStep.output, Sql.firstPermits, sendStatements]

/-- For every script of one statement, database, environment and property {lit}`E` of a result code:
the run of the script returns an error with {lit}`E` exactly when the output of the step of the
statement on the new connection is such an error. Proof sketch: as {name}`Run.send_returnsResult_iff`. -/
theorem Run.send_returnsError_iff {script : Script} (one : script.statements.length = 1) (db : Database) (env : Env)
    (property : Nat → Prop) :
    (db.run script env).returnsError property ↔
      (runScriptStep runContext env.clock 0 (db.raw.connection env.counters)
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2).output.returnsError property := by
  obtain ⟨⟨statement, values⟩, same⟩ := List.length_eq_one_iff.mp one
  obtain rfl : script = ⟨[(statement, values)]⟩ := by cases script; simp_all
  change ((send ⟨[(statement, values)]⟩).run db env).returnsError property ↔ _
  rw [Run.returnsError_iff]
  simp only [Sql.run, Run.ofValid, send, Sql.runFrom_send, List.getElem_cons_zero]
  cases step : runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement values with
  | ended reason =>
    simp [SqlRun.ofScript, runScriptFrom, step, ScriptRun.ended, Output.endsRun, RunStep.output,
      Output.returnsError]
  | continued actual next others =>
    have ends := (runScriptStep_continued step).2
    simp [SqlRun.ofScript, runScriptFrom, step, ScriptRun.ended, ends, RunStep.output]

/-- For every script of one statement, database, environment and property {lit}`Q` of a result: the
run of the script ({name}`send`) returns a result with {lit}`Q` exactly when the run of its program
{name}`query` does. Proof sketch: both are the output of the same step
({name}`Run.send_returnsResult_iff`, {name}`Run.query_returnsResult_iff`). -/
theorem Run.send_returnsResult_iff_query {script : Script} (one : script.statements.length = 1) (db : Database)
    (env : Env) (property : Bags.Ranked (List Value) → Prop) :
    (db.run script env).returnsResult property ↔ (db.run (query script one) env).returnsResult property :=
  (Run.send_returnsResult_iff one db env property).trans (Run.query_returnsResult_iff one db env property).symm

/-- For every script of one statement, database, environment and property {lit}`E` of a result code:
the run of the script ({name}`send`) returns an error with {lit}`E` exactly when the run of its
program {name}`query` does. Proof sketch: as {name}`Run.send_returnsResult_iff_query`. -/
theorem Run.send_returnsError_iff_query {script : Script} (one : script.statements.length = 1) (db : Database)
    (env : Env) (property : Nat → Prop) :
    (db.run script env).returnsError property ↔ (db.run (query script one) env).returnsError property :=
  (Run.send_returnsError_iff one db env property).trans (Run.query_returnsError_iff one db env property).symm

end Belay.Sqlite
