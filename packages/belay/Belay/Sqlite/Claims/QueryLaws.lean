import Belay.Sqlite.Claims.ResultSteps
import Belay.Sqlite.Claims.ScriptSuccess

set_option doc.verso true

/-! The run observations of a query and its output: for a query script ({lit}`Script.isQuery`), the
run in the default environment returns a result or an error exactly when the output of the query
({lit}`Script.outputOn`) does. {lit}`Holds`, {lit}`Empty` and {lit}`Fails` are such observations, so
a law about the output of a query gives a law about them. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every query script, its statements are exactly one statement with its bound values. Proof
sketch: the empty and multiple-statement cases fail {name}`Script.isQuery`. -/
theorem Script.singleton_of_isQuery {script : Script} (query : script.isQuery = true) :
    ∃ statement values, script.statements = [(statement, values)] := by
  cases found : script.statements with
  | nil => simp [Script.isQuery, found] at query
  | cons head tail =>
    cases tail with
    | nil => exact ⟨head.1, head.2, rfl⟩
    | cons next tail => simp [Script.isQuery, found] at query

/-- For every query script and database, the script is one statement with its values, and the output
of the script on the database ({name}`Script.outputOn`) is the output of the step of that statement on
the connection of the database, with no clock, at index 0. Proof sketch: the run of a script of one
statement gives the output of its one step, also when the step ends the run. -/
theorem Script.outputOn_isQuery {script : Script} (query : script.isQuery = true) (db : Database) :
    ∃ statement values, script.statements = [(statement, values)] ∧
      script.outputOn db = some (runScriptStep runContext none 0 db.raw.connection statement values).output := by
  obtain ⟨statement, values, one⟩ := Script.singleton_of_isQuery query
  refine ⟨statement, values, one, ?_⟩
  unfold Script.outputOn Database.Raw.run Script.runOn
  rw [one]
  cases step : runScriptStep runContext none 0 db.raw.connection statement values <;>
    simp [runScriptFrom, step, RunStep.output]

/-- For every query script, database and property {lit}`Q` of a result: the run of the script in the
default environment returns a result with {lit}`Q` ({name}`Run.returnsResult`) exactly when the script
has an output on the database ({name}`Script.outputOn`) that returns a result with {lit}`Q`. Proof
sketch: {name}`Run.send_returnsResult_iff` reads the step of the one statement, and
{name}`Script.outputOn_isQuery` gives the same step. -/
theorem Script.returnsResult_iff_outputOn {script : Script} (query : script.isQuery = true) (db : Database)
    (property : Bags.Ranked (List Value) → Prop) :
    (db.run script).returnsResult property ↔
      ∃ output, script.outputOn db = some output ∧ output.returnsResult
          ((send script).firstPermits none 0 db.raw.connection) property := by
  obtain ⟨statement, values, one, found⟩ := Script.outputOn_isQuery query db
  have length : script.statements.length = 1 := by simp [one]
  rw [Run.send_returnsResult_iff length db Env.default property, found]
  simp only [Option.some.injEq, exists_eq_left']
  have same : script.statements[0]'(by rw [length]; exact Nat.one_pos) = (statement, values) := by simp [one]
  rw [same]
  simp [send, one, sendStatements, Sql.firstPermits, Env.default]

/-- For every query script, database and property {lit}`E` of a result code: the run of the script in
the default environment returns an error with {lit}`E` ({name}`Run.returnsError`) exactly when the
script has an output on the database that is such an error. Proof sketch: as
{name}`Script.returnsResult_iff_outputOn`, with {name}`Run.send_returnsError_iff`. -/
theorem Script.returnsError_iff_outputOn {script : Script} (query : script.isQuery = true) (db : Database)
    (property : Nat → Prop) :
    (db.run script).returnsError property ↔
      ∃ output, script.outputOn db = some output ∧ output.returnsError property := by
  obtain ⟨statement, values, one, found⟩ := Script.outputOn_isQuery query db
  have length : script.statements.length = 1 := by simp [one]
  rw [Run.send_returnsError_iff length db Env.default property, found]
  simp only [Option.some.injEq, exists_eq_left']
  have same : script.statements[0]'(by rw [length]; exact Nat.one_pos) = (statement, values) := by simp [one]
  rw [same]
  rfl

/-- For every query script, database, output and property {lit}`Q` of a result: if the output of the
script on the database is the output, then the run of the script in the default environment returns
a result with {lit}`Q` exactly when the output does. Proof sketch:
{name}`Script.returnsResult_iff_outputOn`. -/
theorem Script.returnsResult_of_outputOn {script : Script} (query : script.isQuery = true) {db : Database}
    {output : Output} (found : script.outputOn db = some output) (property : Bags.Ranked (List Value) → Prop) :
    (db.run script).returnsResult property ↔
        output.returnsResult ((send script).firstPermits none 0 db.raw.connection) property := by
  simp [Script.returnsResult_iff_outputOn query, found]

/-- For every query script, database, output and property {lit}`E` of a result code: if the output of
the script on the database is the output, then the run of the script in the default environment
returns an error with {lit}`E` exactly when the output is such an error. Proof sketch:
{name}`Script.returnsError_iff_outputOn`. -/
theorem Script.returnsError_of_outputOn {script : Script} (query : script.isQuery = true) {db : Database}
    {output : Output} (found : script.outputOn db = some output) (property : Nat → Prop) :
    (db.run script).returnsError property ↔ output.returnsError property := by
  simp [Script.returnsError_iff_outputOn query, found]

/-- For every query script, database and output of the script on the database: {name}`Holds` of the
script holds exactly when the output is rows that are not empty, or a nonempty choice of results of
which none is empty, or a permitted output with a row in the sample and each admitted result
({name}`Output.hasRows`); an error, done or unmodeled output gives false. Proof sketch:
{name}`Script.returnsResult_of_outputOn` and {name}`Output.hasRows_iff_returnsResult`. -/
theorem Holds.iff_of_outputOn {script : Script} {db : Database} {output : Output}
    (found : script.outputOn db = some output) (query : script.isQuery = true := by check_query) :
    Holds script db query ↔
        output.hasRows ((send script).firstPermits none 0 db.raw.connection) = true := by
  rw [Holds, Script.returnsResult_of_outputOn query found, Output.hasRows_iff_returnsResult]

/-- For every query script, database and output of the script on the database: {name}`Empty` of the
script holds exactly when the output is empty rows, or a nonempty choice of results of which each is
empty, or a permitted output with an empty sample and only empty admitted results
({name}`Output.hasNoRows`);
an error, done or unmodeled output gives false. Proof sketch:
{name}`Script.returnsResult_of_outputOn` and {name}`Output.hasNoRows_iff_returnsResult`. -/
theorem Empty.iff_of_outputOn {script : Script} {db : Database} {output : Output}
    (found : script.outputOn db = some output) (query : script.isQuery = true := by check_query) :
    Empty script db query ↔
        output.hasNoRows ((send script).firstPermits none 0 db.raw.connection) = true := by
  rw [Empty, Script.returnsResult_of_outputOn query found, Output.hasNoRows_iff_returnsResult]

/-- For every query script, database and output of the script on the database: {name}`Fails` of the
script holds exactly when the output is an error ({name}`Output.isError`). Proof sketch:
{name}`Script.returnsError_of_outputOn` and {name}`Output.isError_iff_returnsError`. -/
theorem Fails.iff_of_outputOn {script : Script} {db : Database} {output : Output}
    (found : script.outputOn db = some output) (query : script.isQuery = true := by check_query) :
    Fails script db query ↔ output.isError = true := by
  rw [Fails, Script.returnsError_of_outputOn query found, Output.isError_iff_returnsError]

/-! The laws of {lit}`Holds`, {lit}`Empty` and {lit}`Fails` (ADR 0017, S2): at most one of them holds
for a query and a database, so {lit}`¬ Holds q db` follows from {lit}`Empty q db` and from
{lit}`Fails q db`. None of them holds when the output is {lit}`Output.unmodeled`, so the three do
not cover every case. -/

/-- For every query {lit}`q` and database {lit}`db`: if {name}`Holds` of {lit}`q` on {lit}`db`
holds, then {name}`Empty` of {lit}`q` on {lit}`db` does not. Proof sketch: both read the same output
({name}`Script.returnsResult_iff_outputOn`). Apply {name}`Output.hasRows_not_hasNoRows`. -/
theorem Holds.not_empty {q : Script} {db : Database} {query : q.isQuery = true}
    (holds : Holds q db query) : ¬ Empty q db query := by
  obtain ⟨output, found, holds⟩ :=
    (Script.returnsResult_iff_outputOn query db _).mp holds
  rw [Empty, Script.returnsResult_of_outputOn query found]
  rw [← Output.hasNoRows_iff_returnsResult]
  simp [output.hasRows_not_hasNoRows _ ((output.hasRows_iff_returnsResult _).mpr holds)]

/-- For every query {lit}`q` and database {lit}`db`: if {name}`Holds` of {lit}`q` on {lit}`db`
holds, then {name}`Fails` of {lit}`q` on {lit}`db` does not. Proof sketch: both read the same output
({name}`Script.returnsResult_iff_outputOn`), and the cases of the output. -/
theorem Holds.not_fails {q : Script} {db : Database} {query : q.isQuery = true}
    (holds : Holds q db query) : ¬ Fails q db query := by
  obtain ⟨output, found, holds⟩ :=
    (Script.returnsResult_iff_outputOn query db _).mp holds
  rw [Fails, Script.returnsError_of_outputOn query found]
  cases output <;> simp_all [Output.returnsResult, Output.returnsError]

/-- For every query {lit}`q` and database {lit}`db`: if {name}`Empty` of {lit}`q` on {lit}`db`
holds, then {name}`Fails` of {lit}`q` on {lit}`db` does not. Proof sketch: both read the same output
({name}`Script.returnsResult_iff_outputOn`), and the cases of the output. -/
theorem Empty.not_fails {q : Script} {db : Database} {query : q.isQuery = true}
    (empty : Empty q db query) : ¬ Fails q db query := by
  obtain ⟨output, found, empty⟩ :=
    (Script.returnsResult_iff_outputOn query db _).mp empty
  rw [Fails, Script.returnsError_of_outputOn query found]
  cases output <;> simp_all [Output.returnsResult, Output.returnsError]

open Belay.Sqlite Belay.Sqlite.Model

/-- For every query script and database, the default run's output list is the singleton
list of its query observation. Proof sketch: a query has one statement, and either its
ending step or its continuing step contributes exactly one output. -/
theorem Script.query_outputs {script : Script} (query : script.isQuery = true) (db : Database) :
    (db.run script).outputs = (script.outputOn db).toList := by
  obtain ⟨statement, values, one⟩ := Script.singleton_of_isQuery query
  rw [Script.run_outputs]
  unfold Script.outputOn Database.Raw.run Script.runOn
  rw [one]
  cases step : runScriptStep runContext none 0 db.raw.connection statement values <;>
    simp [Env.default, runScriptFrom, step]

/-- For every query and database, its default run succeeds exactly when {name}`Fails` is
false and its query output does not end the run. The ending-output condition excludes
unmodeled queries, including clock reads in the default environment. Proof sketch: the
query has one output; inspect its five possible constructors. -/
theorem Script.query_allOk_iff {script : Script} (query : script.isQuery = true) (db : Database) :
    (db.run script).outputs.allOk = true ↔
      ¬ Fails script db query ∧ (script.outputOn db).any Output.endsRun = false := by
  rw [Script.query_outputs query db, Fails, Script.returnsError_iff_outputOn query]
  cases found : script.outputOn db with
  | none => simp [List.allOk]
  | some output => cases output <;> simp [List.allOk, Output.returnsError, ResponseStatus.ok, Output.isError, Output.endsRun]

/-- For every query and predicate, if every database satisfying the predicate has neither a
query error nor an ending query output in the default environment, the query succeeds.
Proof sketch: {name}`Script.query_allOk_iff` supplies the default output check and
{name}`Succeeds.of_default` extends it to every complete environment. -/
theorem Succeeds.of_query {script : Script} {predicate : Database → Prop} (query : script.isQuery = true)
    (success : ∀ db, predicate db → ¬ Fails script db query ∧
      (script.outputOn db).any Output.endsRun = false) : Succeeds script predicate :=
  Succeeds.of_default (Script.noInsertSelect_of_isQuery query) fun db holds =>
    (Script.query_allOk_iff query db).mpr (success db holds)

/-- For every query and predicate, if the query holds on every database satisfying the
predicate, it succeeds. Proof sketch: a row-bearing output is neither an error nor an
ending output; {name}`Succeeds.of_query` then covers every environment. -/
theorem Succeeds.of_holds {script : Script} {predicate : Database → Prop} {query : script.isQuery = true}
    (holds : ∀ db, predicate db → Holds script db query) : Succeeds script predicate := by
  apply Succeeds.of_query query
  intro db condition
  obtain ⟨output, found, rows⟩ := (Script.returnsResult_iff_outputOn query db _).mp (holds db condition)
  rw [Fails, Script.returnsError_of_outputOn query found]
  cases output <;> simp_all [Output.returnsResult, Output.returnsError, Output.endsRun]

open Belay.Sqlite.Model

/-- For every script that starts with a statement and every database, the output of the script
({name}`Script.outputOn`) is the output of the step of the statement on the connection to the
database ({name}`runScriptStep_output`): the reason of the restriction when resolution refuses it,
and otherwise {name}`resolvedStepOutput` of the resolved statement. Proof sketch: the first output of
a run is the output of its first step ({name}`runScriptFrom_head_cons`). -/
theorem Script.outputOn_eq_step (script : Script) (db : Database) (statement : Syntax.Statement)
    (parameters : List Value) (rest : List (Syntax.Statement × List Value))
    (head : script.statements = (statement, parameters) :: rest) :
    script.outputOn db =
      some (match resolveStatement runContext db.raw.connection.resolveState statement with
        | .error restriction => .unmodeled restriction.reason
        | .ok (resolved, _) => resolvedStepOutput none 0 db.raw.connection parameters resolved) := by
  unfold Script.outputOn Database.Raw.run Script.runOn
  rw [head, runScriptFrom_head_cons, runScriptStep_output]
  rfl

/-- For a script beginning with a successfully resolved statement of any kind, its output on a database
is the resolved statement's output on that database's connection with no clock at index zero. Proof sketch: take the first step output and substitute the resolution. -/
theorem Script.outputOn_resolved (script : Script) (db : Database) (statement : Syntax.Statement)
    (parameters : List Value) (rest : List (Syntax.Statement × List Value))
    (kind : Resolved.Statement) (after : ResolveState)
    (head : script.statements = (statement, parameters) :: rest)
    (resolved : resolveStatement runContext db.raw.connection.resolveState statement =
      .ok (kind, after)) :
    script.outputOn db =
      some (resolvedStepOutput none 0 db.raw.connection parameters kind) := by
  rw [Script.outputOn_eq_step script db statement parameters rest head, resolved]

end Belay.Sqlite
