import Belay.Sqlite.Claims.ExecutionObservations

set_option doc.verso true

/-! Compare the last outputs of two SQL scripts through their execution branches. -/

namespace Belay.Sqlite

/-- The last output of the actual execution of {name}`send` and the predicate of last
outputs permitted by its execution branches. An empty script produces {lean}`(none : Option Output)`.
Only outputs produced by the script contribute to the profile. -/
def Script.lastOutputProfile (s : Script) (start : ExecutionContext) :
    Option Output × (Option Output → Prop) :=
  observationProfile ((send s).runFrom start.clock start.index start.connection)
    ((send s).Branch start.clock start.index start.connection)
    (fun run => run.outputs.getLast?)

/-- For every database with the given catalog and every complete environment, the two scripts
permit the same last outputs from the same fresh connection, and their actual last outputs are
equal: neither script gives an output, or both give an output and the two outputs are equal.
Two outputs are equal when they are of the same kind, and

* for rows, the tie groups in their order and the rows of each group, with their duplicates and
  without their order, are the same;
* for a statement without rows, the number of changed rows is the same;
* for an error, the result code is the same;
* for a choice of results, the lists of ranked results are the same;
* for a statement that the model does not describe, the reason is the same.

Earlier errors can precede another output.
Use {name}`Script.lastOutputProfile` to compare scripts at a supplied context. -/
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

/-- A last-output plan maps a starting database and environment to an actual last output
and a predicate describing all permitted last outputs. Use {lean}`(none : Option Output)` for
an execution that produces no output. -/
abbrev LastOutputPlan := Database → Env → Option Output × (Option Output → Prop)

/-- For every database with the given catalog and every complete environment, the plan
gives exactly the actual and permitted last outputs of the script at the fresh connection. -/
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

/-- If every branch of a send from a fresh connection ends with the given output, its
profile has that actual output and permits precisely that output. Proof sketch: the actual
run is one branch. Every witness of a permitted output therefore gives the same value. -/
theorem Script.lastOutputProfile_of_check (p : Script) (db : Database) (env : Env) (out : Output)
    (h : (send p).check (fun _ final => final.outputs.getLast? = some out) (.initial db env)) :
    p.lastOutputProfile (.initial db env) = (some out, fun o => some out = o) := by
  let s := ExecutionContext.initial db env
  have every (run : SqlRun (List Output)) (branch : (send p).Branch s.clock s.index s.connection run) :
      run.outputs.getLast? = some out := by
    have h' := h _ branch
    cases val : run.value <;> simp [val, ExecutionContext.finish, ExecutionContext.initial] at h' <;> exact h'
  have actual := Sql.Branch.actual (send p) s.clock s.index s.connection
  exact Prod.ext (every _ actual) (funext fun o => propext
    ⟨fun ⟨run, branch, eq⟩ => (every run branch).symm.trans eq,
     fun eq => ⟨_, actual, (every _ actual).trans eq⟩⟩)

/-- At a fresh connection, if both sends establish the same final output on every
branch, their last-output profiles agree. Proof sketch: each actual run is a branch,
so both profiles contain exactly the supplied output. -/
theorem Script.lastOutputProfile_eq_of_check (a b : Script) (db : Database) (env : Env) (out : Output)
    (left : (send a).check (fun _ final => final.outputs.getLast? = some out) (ExecutionContext.initial db env))
    (right : (send b).check (fun _ final => final.outputs.getLast? = some out) (ExecutionContext.initial db env)) :
    a.lastOutputProfile (ExecutionContext.initial db env) = b.lastOutputProfile (ExecutionContext.initial db env) := by
  exact (a.lastOutputProfile_of_check db env out left).trans (b.lastOutputProfile_of_check db env out right).symm

end Belay.Sqlite

/-! Laws that change one result claim of a run ({name}`Belay.Sqlite.Run.returnsResult`) into
another: a claim on each list that a ranked result permits ({name}`Belay.Sqlite.Run.returnsLists`)
gives the claim on the rows that a program gets ({name}`Belay.Sqlite.Model.sampleRows`), and a
claim on each row of the bag ({name}`Belay.Sqlite.Run.returnsRows`) is a claim on each row of
each permitted list. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every run and property {lit}`P` of a list of rows: if each list of rows that a result of
the run permits has {lit}`P` ({name}`Run.returnsLists`), then the run returns a result whose rows
in the order of its sample ({name}`sampleRows`) have {lit}`P`. The sample is the list that a
program of a check gets for the result. Proof sketch: the sample is a list that the result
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
  | continued actual next others => simp [Run.returnsResult, Sql.runFrom, Sql.firstPermits, step,
      RunStep.output]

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
  | continued actual next others => simp [Run.returnsError, Sql.runFrom, step, RunStep.output]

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
