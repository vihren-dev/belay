import Belay.Sqlite.Claims.ProgramSuccess
import Belay.Sqlite.Program.EnvironmentLaws

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite Belay.Sqlite.Model

/-- For every script, database and environment, its public output list equals the model's
output list from the environment's clock and counters. Proof sketch: the program is
{name}`send`, whose run is the model's script run; validity leaves its outputs unchanged. -/
theorem Script.run_outputs (script : Script) (db : Database) (env : Env) :
    (db.run script env).outputs =
      (runScriptFrom runContext env.clock 0 (db.raw.connection env.counters) script.statements).outputs := by
  change ((send script).run db env).outputs = _
  rw [Sql.run_outputs, send, Sql.runFrom_send]
  rfl

/-- For every list of statements, clock, index and connection, if sending the statements succeeds on
every branch, the model's own run of the statements has no error or ending output. The converse holds
for statements that have one execution each ({lit}`Sql.succeedsFrom_sendStatements`). Proof sketch:
the sample run succeeds by {name}`Sql.SucceedsFrom.allOk`. Sending the statements preserves the
model's output list by {name}`Sql.runFrom_send`. -/
theorem Sql.allOk_of_succeedsFrom_send (statements : List (Syntax.Statement × List Value)) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      (sendStatements statements).SucceedsFrom clock index connection →
        (runScriptFrom runContext clock index connection statements).outputs.allOk = true := by
  intro clock index connection success
  simpa only [Sql.runFrom_send, SqlRun.ofScript] using
    Sql.SucceedsFrom.allOk _ _ _ _ success

/-- For every list of statements, clock, index and connection, assume that {name}`ScriptConditionsWith`
excludes both CREATE TABLE AS SELECT and INSERT from a query without rules at each resolved step.
Sending the statements succeeds on every branch exactly when their model run has no error
or ending output.
Scripts do not choose later statements from earlier results. Proof sketch: induction on
the statements; mapping the accumulated outputs leaves success unchanged, so all alternative
continuations require the same remaining script. The direction from success to the model run holds without
the condition ({name}`Sql.allOk_of_succeedsFrom_send`). -/
theorem Sql.succeedsFrom_sendStatements (statements : List (Syntax.Statement × List Value)) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      ScriptConditionsWith (fun _ => True) (fun _ _ _ resolved _ => resolved.fromQuery = false) runContext clock index connection statements →
      ((sendStatements statements).SucceedsFrom clock index connection ↔
        (runScriptFrom runContext clock index connection statements).outputs.allOk = true) := by
  intro clock index connection single
  refine ⟨Sql.allOk_of_succeedsFrom_send statements clock index connection, ?_⟩
  induction statements generalizing index connection with
  | nil => simp [sendStatements, Sql.SucceedsFrom]
  | cons head tail later =>
    rcases head with ⟨statement, values⟩
    simp only [sendStatements, runScriptFrom]
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason => simp [List.allOk, ResponseStatus.ok, Output.endsRun]
    | continued output next others =>
      obtain ⟨noOthers, restSingle⟩ := ScriptConditionsWith.single_step single step
      rw [Sql.succeedsFrom_continued step noOthers]
      simp only [List.allOk, List.all_cons, ResponseStatus.ok, Bool.and_eq_true]
      rintro ⟨⟨ok, _⟩, tailOk⟩
      refine ⟨by simpa using ok, ?_⟩
      apply (Reply.checked_iff _ _ output (Reply.continued_sample step {output, next} List.mem_cons_self)).mpr
      intro reply _
      exact (Sql.succeedsFrom_map _ _ _ _ _).mpr (later _ _ restSingle tailOk)

/-- For every script and database predicate, assume no statement in the script consumes a query
({name}`Syntax.Statement.consumesQuery`). The script succeeds exactly when its public run has no error
or ending output for every database satisfying the predicate and every complete environment.
Both sides hold vacuously when no database satisfies the predicate.
Proof sketch: {name}`Sql.succeedsFrom_sendStatements` removes the unused result branches, with the condition of
one execution from {name}`ScriptConditionsWith.of_not_insertSelect`;
{name}`Sql.runFrom_send` and {name}`Sql.run_outputs` identify the public outputs. -/
theorem Succeeds.script_iff (script : Script) (predicate : Database → Prop)
    (single : ∀ entry ∈ script.statements, entry.1.consumesQuery = false) :
    Succeeds script predicate ↔
      ∀ db, predicate db → ∀ env : Env, env.Complete → (db.run script env).outputs.allOk = true := by
  simp only [Succeeds, Database.run, Sql.run_outputs]
  change (∀ db, predicate db → ∀ env : Env, env.Complete →
    (sendStatements script.statements).SucceedsFrom env.clock 0 (db.raw.connection env.counters)) ↔
    (∀ db, predicate db → ∀ env : Env, env.Complete →
      ((sendStatements script.statements).runFrom env.clock 0 (db.raw.connection env.counters)).outputs.allOk = true)
  simp only [Sql.succeedsFrom_sendStatements _ _ _ _
      (ScriptConditionsWith.of_not_insertSelect runContext _ _ _ _ single),
    Sql.runFrom_send, SqlRun.ofScript]

/-- For every script, database and environment, if all default-run outputs succeed, the
outputs also succeed in that environment. Proof sketch: no successful output ends at a
missing clock or counter, so {name}`Script.run_env` identifies the two runs. -/
theorem Script.allOk_env {script : Script} {db : Database}
    (success : (db.run script).outputs.allOk = true) (env : Env) :
    (db.run script env).outputs.allOk = true := by
  have quiet := fun output member => ((List.allOk_iff _).mp success output member).2
  have noClock : Output.unmodeled clockUnmodeled ∉ (db.run script).outputs := by
    intro member
    have := quiet _ member
    simp [Output.endsRun] at this
  have known : ∀ output ∈ (db.run script).outputs, output.endsAtUnknownCounter = false := by
    intro output member
    cases found : output.endsAtUnknownCounter
    · rfl
    · have ends := Output.endsRun_of_endsAtUnknownCounter found
      rw [quiet output member] at ends
      cases ends
  rw [Script.run_env script db env noClock known]
  exact success

/-- For every script and predicate, assume no statement in the script consumes a query
({name}`Syntax.Statement.consumesQuery`). If every database satisfying the predicate has a
successful default run, the script succeeds. This sufficient condition need not hold for a
script that reads the clock. Proof sketch: {name}`Script.allOk_env` gives every complete
environment, and {name}`Succeeds.script_iff` gives success. -/
theorem Succeeds.of_default {script : Script} {predicate : Database → Prop}
    (single : ∀ entry ∈ script.statements, entry.1.consumesQuery = false)
    (success : ∀ db, predicate db → (db.run script).outputs.allOk = true) : Succeeds script predicate :=
  (Succeeds.script_iff script predicate single).mpr fun db holds env _ => Script.allOk_env (success db holds) env

/-- For every database and two scripts, under the hypotheses of {name}`Script.run_append`,
their concatenation's public run has no error or ending output exactly when both the first
run and the second run on its resulting database have none. These are default-environment
runs; the hypotheses exclude the counter-reset difference between the two connections.
Proof sketch: {name}`Script.run_append` concatenates the output lists, and checking all
outputs of a concatenation checks each list. -/
theorem Script.allOk_append (db : Database) (first second : Script)
    (outside : (db.run first).transaction = none)
    (setting : (db.run first).foreignKeys = false)
    (recursive : (db.run first).recursiveTriggers = false)
    (modeled : ∀ output ∈ (db.run first).outputs, output.endsRun = false)
    (modeledLater : ∀ output ∈ ((db.run first).db.run second).outputs, output.endsRun = false) :
    (db.run (first ++ second)).outputs.allOk = true ↔
      (db.run first).outputs.allOk = true ∧ ((db.run first).db.run second).outputs.allOk = true := by
  rw [Script.run_append db first second outside setting recursive modeled modeledLater]
  simp only [List.allOk, List.all_append, Bool.and_eq_true]

open Belay.Sqlite Belay.Sqlite.Model

/-- For every one-statement CREATE INDEX script, with or without {lit}`IF NOT EXISTS`
({lit}`ifNotExists`), database and environment, its public run has neither an error nor an
ending output exactly when one of these holds:

* the clause is present and the statement is a no-op ({name}`createIndexKept`: the table
  exists, no name is reserved, and an index has the name);
* the table and name checks, term and filter resolution, and required uniqueness all hold
  ({name}`CreateIndexConditions`). A nonunique index requires no uniqueness of rows.

Without the clause only the second item can hold. Proof sketch: validity aligns the row
lists with the catalog; the shared model step law gives the only output of this script. -/
theorem Script.createIndex_allOk_iff {script : Script} {name tableName : Identifier}
    {unique : Bool} {terms : List Syntax.OrderTerm} {filter : Option Syntax.Expr} {ifNotExists : Bool}
    {parameters : List Value}
    (head : script.statements = [(.createIndex name unique tableName terms filter ifNotExists, parameters)])
    (db : Database) (env : Env) :
    (db.run script env).outputs.allOk = true ↔
      (ifNotExists = true ∧ createIndexKept db.raw.catalog name tableName = true) ∨
        CreateIndexConditions runContext db.raw name unique tableName terms filter := by
  rw [Script.run_outputs, head]
  have output := runScriptStep_createIndex_ok_iff runContext env.clock 0
    (db.raw.connection env.counters) parameters name tableName unique terms filter ifNotExists
    db.valid.admitted.rowsShaped.1
  change _ ↔ (ifNotExists = true ∧ createIndexKept db.raw.catalog name tableName = true) ∨
    CreateIndexConditions runContext db.raw name unique tableName terms filter at output
  cases step : runScriptStep runContext env.clock 0 (db.raw.connection env.counters)
      (.createIndex name unique tableName terms filter ifNotExists) parameters <;>
    simpa [runScriptFrom, step, RunStep.output, List.allOk, ResponseStatus.ok, Output.isError, Output.endsRun] using output

/-- For every one-statement CREATE INDEX script, with or without {lit}`IF NOT EXISTS`, and
database predicate, the script succeeds exactly when every database satisfying the predicate
has a no-op statement (the clause is present and {name}`createIndexKept` holds) or meets
{name}`CreateIndexConditions`. Both sides hold when no database satisfies the predicate. Proof sketch: the preceding
output equivalence holds in every environment; one complete environment supplies the
necessary direction, and the same conditions supply every environment for the converse. -/
theorem Succeeds.iff_createIndex {script : Script} {name tableName : Identifier}
    {unique : Bool} {terms : List Syntax.OrderTerm} {filter : Option Syntax.Expr} {ifNotExists : Bool}
    {parameters : List Value}
    (head : script.statements = [(.createIndex name unique tableName terms filter ifNotExists, parameters)])
    (predicate : Database → Prop) :
    Succeeds script predicate ↔ ∀ db, predicate db →
      (ifNotExists = true ∧ createIndexKept db.raw.catalog name tableName = true) ∨
        CreateIndexConditions runContext db.raw name unique tableName terms filter := by
  rw [Succeeds.script_iff script predicate (by simp [head, Syntax.Statement.consumesQuery])]
  simp only [Script.createIndex_allOk_iff head]
  constructor
  · intro success db holds
    exact success db holds { Env.atTime 0 with counters := Counters.newConnection } ⟨rfl, rfl, rfl, rfl⟩
  · intro conditions db holds _ _
    exact conditions db holds

end Belay.Sqlite
