import Belay.Sqlite.Claims.QueryLaws
import Belay.Sqlite.Claims.ExecutionObservations

set_option doc.verso true

/-!
Single-state query observation in an execution context. {lit}`Script.outputIn` is the output of
a one-statement query when the model runs it from the clock, next index and connection of a
context. {lit}`Holds.inContext` asserts that this output has rows. {lit}`Holds.reached` asserts
the same at the default observation of the database that a context sees, which is how
{lit}`Holds` observes a database. No second interpreter exists: both use the model's script run.
-/

namespace Belay.Sqlite
open Model

/-- The output that a script gives when it runs from the supplied execution context: the
first output of the model's run from the context's clock, next statement index and connection
({name}`Belay.Sqlite.Model.runScriptFrom`). It reads the actual clock, counters, settings and
open transaction of the context. It executes nothing for the proof: the run is only observed,
so the context keeps its index, trace and connection. For a one-statement query, this is the
output of that statement; {lean}`(none : Option Output)` is the output of an empty script.
Use {name}`Script.outputOn` for the default observation of a database. -/
def Script.outputIn (script : Script) (context : ExecutionContext) : Option Output :=
  (runScriptFrom runContext context.clock context.index context.connection script.statements).outputs.head?

/-- The context in which {name}`Script.outputOn` observes a plain database: no clock, index zero,
the idle connection with unknown counters, foreign keys off, no open transaction and an empty
trace. -/
def Database.Raw.observationContext (raw : Database.Raw) : ExecutionContext :=
  ⟨none, 0, raw.connection, [], []⟩

/-- The context of the default observation of the database that a context sees: the database of the
connection, observed as {name}`Script.outputOn` observes a database. The clock, index, counters,
settings and open transaction of the original context do not take part. -/
def ExecutionContext.defaultObservation (context : ExecutionContext) : ExecutionContext :=
  Database.Raw.observationContext context.connection.state.database

/-- For every database, {name}`Script.outputOn` is the real-context observation at the default
observation context of the plain database. Proof sketch: both unfold to the head output of the
run from the idle connection; the definitions agree by computation. -/
theorem Script.outputOn_eq_outputIn (script : Script) (db : Database) :
    script.outputOn db = script.outputIn db.raw.observationContext := rfl

/-- The real-context assertion: the single read-only query gives at least one row, for every
result that SQLite may give for it, when it runs from the supplied context. In terms of the
formula, the output of the query at the context ({name}`Script.outputIn`) is {name}`Output.rows`
with at least one row, or {name}`Output.oneOf` with at least one result and a row in each result.
For {name}`Output.permitted`, the sample and each result that the statement permits must have a row.
A missing output, a completion and an empty choice give false. The query uses the actual clock at
the context's next statement index, the actual counters, the settings
and the open transaction. It does not hold when the output is empty, an error or unmodeled, for
example for a clock read in a context without a clock. It runs no step of the program: the
context keeps its index and trace. Use {lit}`Holds.reached` for the default observation. -/
def Holds.inContext (script : Script) (context : ExecutionContext)
    (_query : script.isQuery = true := by check_query) : Prop :=
  (script.outputIn context).any (·.hasRows ((send script).firstPermits
    context.clock context.index context.connection)) = true

noncomputable instance (script : Script) (context : ExecutionContext)
    (query : script.isQuery = true) :
    Decidable (Holds.inContext script context query) :=
  inferInstanceAs (Decidable (_ = true))

/-- The default assertion at a context: {name}`Holds` of the query, observed on the database that
the context's connection sees. It uses the default observation of that database
({name}`ExecutionContext.defaultObservation`): no clock, unknown counters, foreign keys off and no
open transaction, whatever the context has. So it does not state a fact about the actual clock,
counters or settings, and it does not require a fresh run. For example, it holds in a context
whose open transaction has inserted the row that the query needs. -/
def Holds.reached (script : Script) (context : ExecutionContext)
    (query : script.isQuery = true := by check_query) : Prop :=
  Holds.inContext script context.defaultObservation query

noncomputable instance (script : Script) (context : ExecutionContext)
    (query : script.isQuery = true) :
    Decidable (Holds.reached script context query) :=
  inferInstanceAs (Decidable (_ = true))

/-!
What a program that selects one value and then uses it checks in a fresh run (ADR 0017, S6). A
universal claim about such a program needs three facts: the check of the single-value query is a
statement about its one step ({lit}`check_single_of_statement`), the value that the query returns
is one of the values that the output offers ({lit}`selectedValues`), and a SELECT leaves the
connection as it was ({name}`Belay.Sqlite.Model.runScriptStep_select_keeps`).
-/

open Belay.Sqlite Model

/-- For every script of one statement and every post and context: a program that reads the single
value of the script checks the post exactly when the step of the statement continues, and the post
holds for every execution of the statement and every selected output of it, with the single value of
its rows, at the context after that execution.
Proof sketch: {name}`check_single` and {name}`check_query`; unpack the one statement of the script. -/
theorem check_single_of_statement {statement : Syntax.Statement} {values : List Value}
    (script : Script) (one : script.statements.length = 1) (isStatement : script.statements = [(statement, values)])
    (post : Option Value → ExecutionContext → Prop) (state : ExecutionContext) :
    (single script one).check post state ↔
      match runScriptStep runContext state.clock state.index state.connection statement values with
      | .ended _ => False
      | .continued actual connection others =>
        ∀ found ∈ (RunStep.continued actual connection others).executions, ∀ selected,
          Reply.Allowed
              (runScriptPermits runContext state.clock state.index state.connection statement
                  values) found.output selected →
            post (singleValue (queryResult selected)) (state.next found.output selected found.next) := by
  rw [check_single, check_query]
  obtain ⟨statements⟩ := script
  simp only at isStatement
  subst isStatement
  rfl

/-- All single values in a listed descriptor. A ranking contributes a
value only when it has exactly one row of one column. -/
def selectedValues : Output → List Value
  | .rows result => (singleValue (.ok (sampleRows result))).toList
  | .oneOf alternatives => alternatives.filterMap fun result => singleValue (.ok (sampleRows result))
  | .permitted result => (singleValue (.ok (sampleRows result))).toList
  | _ => []

/-- A concrete singleton must be the entire sample. Proof sketch: both
lists arrange the same bag and permutations of a singleton coincide. -/
private theorem sample_single {r : Bags.Ranked (List Value)} {xs : List (List Value)}
    {v : Value} (arr : r.arrange xs) (single : singleValue (.ok xs) = some v) :
    singleValue (.ok (sampleRows r)) = some v := by
  have perm := Bags.Bag.ofList_eq_iff.mp
    (((Bags.Bag.arrange_apply ..).mp (Bags.Ranked.arrange_toBag (arrange_sampleRows r))).trans
      ((Bags.Bag.arrange_apply ..).mp (Bags.Ranked.arrange_toBag arr)).symm)
  unfold singleValue at single
  split at single
  · rename_i val same
    injection same with same
    subst xs
    rw [List.perm_singleton.mp perm]
    exact single
  all_goals contradiction

/-- Every single value from a listed descriptor occurs in its samples.
Proof sketch: each row reply arranges one of the listed rankings, and
a single row fixes the entire arrangement. -/
theorem mem_selectedValues {permits : Bags.Ranked (List Value) → Prop} {output : Output} {selected : Reply}
    {next : Value} (listed : output.isPermitted = false)
    (choice : Reply.Allowed permits output selected)
    (single : singleValue (queryResult selected) = some next) : next ∈ selectedValues output := by
  cases selected with
  | done | error => contradiction
  | rows xs =>
    cases output <;> simp [Output.isPermitted, Reply.Allowed, Output.Permits] at choice listed
    · simp [selectedValues, sample_single choice single]
    · obtain ⟨r, mem, arr⟩ := choice
      exact List.mem_filterMap.mpr ⟨r, mem, sample_single arr single⟩

/-- An allowed reply carrying one value rules out an error descriptor.
Proof sketch: an error can only deliver an error reply. -/
theorem not_error_of_single {permits : Bags.Ranked (List Value) → Prop} {output : Output} {selected : Reply}
    {next : Value}
    (choice : Reply.Allowed permits output selected)
    (single : singleValue (queryResult selected) = some next) : output.isError = false := by
  cases selected with
  | done | error => contradiction
  | rows xs => cases output <;> first | rfl | contradiction

/-- For every database and every two counters: the resolution state of the idle connection does not
depend on the counters. Proof sketch: the resolution state reads only the database of the connection
and the settings that the idle connection fixes, so both sides unfold to the same value. -/
theorem connection_resolveState (raw : Database.Raw) (first second : Counters) :
    (raw.connection first).resolveState = (raw.connection second).resolveState := rfl

/-- A stopped statement delivered no reply. A continuing statement
returned its single reply and recorded it in the trace. -/
def singleObservation : Option Reply → Option (List Reply) × List Reply
  | none => (none, [])
  | some reply => (some [reply], [reply])

/-- The evaluator records the sampled reply for a single statement.
Proof sketch: unfold the evaluator and split on the step and sample. -/
theorem sendStatements_single_actual (statement : Syntax.Statement) (values : List Value)
    (clock : Option Clock) (index : Nat) (connection : Connection) :
    ((sendStatements [(statement, values)]).runFrom clock index connection).observation =
      singleObservation (Reply.sample? (runScriptStep runContext clock index connection statement values).output) := by
  cases step : runScriptStep runContext clock index connection statement values with
  | ended reason => simp [sendStatements, Sql.runFrom, step, SqlRun.observation, singleObservation, RunStep.output, Reply.sample?]
  | continued output next others =>
    obtain ⟨r, h⟩ := Reply.continued_sample step {output, next} List.mem_cons_self
    change Reply.sample? output = some r at h
    simp [sendStatements, Sql.runFrom, step, SqlRun.observation, singleObservation, RunStep.output, h, Sql.map]

/-- With no partial executions at a stop and one execution on continuation,
a statement either stops or delivers any allowed
reply. Proof sketch: invert the branch and its pure continuation. -/
theorem sendStatements_single_branch (statement : Syntax.Statement) (values : List Value)
    (clock : Option Clock) (index : Nat) (connection : Connection) (observation : Option (List Reply) × List Reply)
    (single : ∀ output next others, runScriptStep runContext clock index connection statement values =
      .continued output next others → others = [])
    (empty : ∀ reason, runScriptStep runContext clock index connection statement values = .ended reason →
      partialExecutions runContext clock index connection statement values = []) :
    (∃ result, (sendStatements [(statement, values)]).Branch clock index connection result ∧
        result.observation = observation) ↔
      let out := (runScriptStep runContext clock index connection statement values).output
      if out.endsRun then observation = singleObservation none else
        ∃ selected, Reply.Allowed (runScriptPermits runContext clock index connection statement values)
          out selected ∧ observation = singleObservation (some selected) := by
  have program : sendStatements [(statement, values)] = .exec statement values (fun reply => .pure [reply]) := rfl
  rw [program]
  cases step : runScriptStep runContext clock index connection statement values with
  | ended reason =>
    simp only [RunStep.output, Output.endsRun, ite_true]
    constructor
    · rintro ⟨result, branch, rfl⟩
      rcases (Sql.branch_stopped_iff step result).mp branch with rfl | ⟨_, member, _⟩
      · rfl
      · rw [empty _ step] at member
        contradiction
    · rintro rfl
      exact ⟨_, (Sql.branch_stopped_iff step _).mpr (.inl rfl), rfl⟩
  | continued output next others =>
    have quiet := (runScriptStep_continued step).2
    simp only [RunStep.output, quiet, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨result, branch, rfl⟩
      obtain ⟨selected, tail, choice, tailBranch, rfl⟩ :=
        (Sql.branch_continued_iff step result (single _ _ _ step)).mp branch
      rw [(Sql.branch_pure_iff _ _ _ _ _).mp tailBranch]
      exact ⟨selected, choice, rfl⟩
    · rintro ⟨selected, choice, rfl⟩
      exact ⟨_, (Sql.branch_continued_iff step _ (single _ _ _ step)).mpr
        ⟨selected, { outputs := [], connection := next, value := some [selected] }, choice, .pure _ _ _ _, rfl⟩, rfl⟩

/-- For two programs that each send one statement, at any inputs, when neither step has
partial executions at a stop or further executions on continuation, if the steps have equal outputs and equal predicates of permitted results
({name}`runScriptPermits`, ADR 0035 D9) then the actual observations are equal and the sets of
branch observations are equal. When the output of the first step is not
{name}`Output.permitted`, equal outputs give the second premise
({name}`runScriptPermits_iff_of_output_eq`); for a permitted output they do not, because two
queries with different meanings can have the same sample. Proof sketch:
{name}`sendStatements_single_actual` and
{name}`sendStatements_single_branch` depend on the step only through its output and its predicate.
-/
theorem sendStatements_single_observations (first second : Syntax.Statement) (firstValues secondValues : List Value)
    (firstClock secondClock : Option Clock) (firstIndex secondIndex : Nat) (firstConnection secondConnection : Connection)
    (firstSingle : ∀ output next others, runScriptStep runContext firstClock firstIndex firstConnection first firstValues =
      .continued output next others → others = [])
    (secondSingle : ∀ output next others, runScriptStep runContext secondClock secondIndex secondConnection second secondValues =
      .continued output next others → others = [])
    (firstEmpty : ∀ reason, runScriptStep runContext firstClock firstIndex firstConnection first firstValues = .ended reason →
      partialExecutions runContext firstClock firstIndex firstConnection first firstValues = [])
    (secondEmpty : ∀ reason, runScriptStep runContext secondClock secondIndex secondConnection second secondValues = .ended reason →
      partialExecutions runContext secondClock secondIndex secondConnection second secondValues = [])
    (same : (runScriptStep runContext firstClock firstIndex firstConnection first firstValues).output =
      (runScriptStep runContext secondClock secondIndex secondConnection second
          secondValues).output)
    (samePermits : ∀ result,
      runScriptPermits runContext firstClock firstIndex firstConnection first firstValues result ↔
        runScriptPermits runContext secondClock secondIndex secondConnection second secondValues
            result) :
    ((sendStatements [(first, firstValues)]).runFrom firstClock firstIndex firstConnection).observation =
      ((sendStatements [(second, secondValues)]).runFrom secondClock secondIndex secondConnection).observation ∧
    ∀ observation,
      (∃ result, (sendStatements [(first, firstValues)]).Branch firstClock firstIndex firstConnection result ∧
        result.observation = observation) ↔
      ∃ result, (sendStatements [(second, secondValues)]).Branch secondClock secondIndex secondConnection result ∧
        result.observation = observation := by
  refine ⟨?_, fun observation => ?_⟩
  · rw [sendStatements_single_actual, sendStatements_single_actual, same]
  · have equal := funext fun result => propext (samePermits result)
    rw [sendStatements_single_branch _ _ _ _ _ _ firstSingle firstEmpty,
      sendStatements_single_branch _ _ _ _ _ _ secondSingle secondEmpty, same, equal]

/-! The read-only observation of a query over two explicit databases (ADR 0017, S6): the current
database of a connection and a fixed initial database, which the query names with the schema
{lit}`before`. The script comes from the translation of {lit}`sql r"SELECT ... FROM before.t"`, which
keeps the parameter plan and the diagnostics of the surface. The observation resolves and runs the
query with the model's resolver and evaluator ({name}`Belay.Sqlite.Model.observeTwoState`); it
changes no database. -/

/-- The output of a script of one {lit}`SELECT` statement over the fixed initial database {lit}`initial`
and the database of {lit}`connection`, at the clock value of the optional clock, with the values that
the script binds to its parameters. For example, with the script {lit}`sql r"SELECT a FROM before.t"`,
the rows are those of the table {lit}`t` of {lit}`initial`, whatever {lit}`connection` holds; with
{lit}`sql r"SELECT a FROM t"` they are the rows of the table {lit}`t` of {lit}`connection`.

A script that is not exactly one query, such as a write or an {lit}`ATTACH` statement, is not
observed: the output is {name}`Belay.Sqlite.Model.Output.unmodeled`. A source of the schema
{lit}`before` is observed only here; the run of the same script
({name}`Script.runOn`) refuses it. Use {name}`Script.runOn` for every script that does not name
the schema {lit}`before`. -/
def Script.observeTwoState (script : Script) (initial : Database.Raw) (connection : Connection)
    (clock : Option Belay.Sqlite.Model.Clock := none) : Output :=
  match script.statements with
  | [(statement, parameters)] =>
    match statement.asQuery? with
    | some (query, subqueries) =>
      Belay.Sqlite.Model.observeTwoState runContext clock 0 initial connection parameters query subqueries
    | none => .unmodeled "A two-state observation reads one SELECT statement; remove the other kind of statement"
  | _ => .unmodeled "A two-state observation reads one SELECT statement; give exactly one statement"

/-- For every initial database, connection, clock and script of one statement that is a query such that neither
the query nor a subquery has a source with a schema name, the observation is the output of the ordinary step of
that statement. In plain words: a script with no source that names a schema is observed as it runs, whatever initial database is given, so the
two-state observation extends the ordinary run and a surface program does not gain a connection to
an initial database. Proof sketch: {name}`Belay.Sqlite.Model.observeTwoState_ordinary`. -/
theorem Script.observeTwoState_ordinary (initial : Database.Raw) (connection : Connection)
    (clock : Option Belay.Sqlite.Model.Clock) (statement : Belay.Sqlite.Model.Syntax.Statement)
    (parameters : List Belay.Sqlite.Model.Value) (query : Belay.Sqlite.Model.Syntax.Subquery)
    (subqueries : List Belay.Sqlite.Model.Syntax.Subquery)
    (found : statement.asQuery? = some (query, subqueries))
    (plain : Belay.Sqlite.Model.usesSchema query subqueries = false) :
    (Script.mk [(statement, parameters)]).observeTwoState initial connection clock =
      (Belay.Sqlite.Model.runScriptStep runContext clock 0 connection statement parameters).output := by
  simp only [Script.observeTwoState, found]
  exact Belay.Sqlite.Model.observeTwoState_ordinary runContext clock 0 initial connection parameters statement
    query subqueries found plain

/-- For every script that is not exactly one statement, the observation is not modeled. In plain
words: an empty script or a script of several statements, such as a write followed by a query, is
refused, and never gives rows. -/
theorem Script.observeTwoState_single (script : Script) (initial : Database.Raw) (connection : Connection)
    (clock : Option Belay.Sqlite.Model.Clock) (notOne : ∀ item, script.statements ≠ [item]) :
    ∃ reason, script.observeTwoState initial connection clock = .unmodeled reason := by
  unfold Script.observeTwoState
  split
  · rename_i statement parameters same
    exact absurd same (notOne _)
  · exact ⟨_, rfl⟩

/-!
Laws of the default and the real-context assertions: when they equal {lit}`Holds`, which output
cases establish them, and the validity of the database that a context sees at the end of a fresh
run.
-/

/-- For every bundled database, environment, program and branch of the program from the fresh
initial connection, the database that the connection of the final context sees is valid under
the pinned profile. Proof sketch: the idle connection has no open-transaction snapshot, so the
start is valid; {name}`Sql.Branch.valid` keeps validity along the branch. -/
theorem ExecutionContext.initial_finish_valid {α : Type} {program : Sql α} (db : Database) {env : Env}
    {result : SqlRun α}
    (branch : program.Branch env.clock 0 (db.raw.connection env.counters) result) :
    ((ExecutionContext.initial db env).finish result).connection.state.database.Valid Profile.pinned :=
  (branch.valid ⟨db.valid, fun _ same => by simp [Database.Raw.connection] at same⟩).1

/-- For every query and context, the real-context assertion holds exactly when the observed
output exists and has rows in every result that SQLite may give. A query with no output, an
error, an unmodeled stop or an empty result does not establish it. Proof sketch: unfold the
assertion and split the optional output. -/
theorem Holds.inContext_iff {script : Script} {context : ExecutionContext}
    {query : script.isQuery = true} : Holds.inContext script context query ↔
      ∃ output, script.outputIn context = some output ∧ output.hasRows ((send script).firstPermits
        context.clock context.index context.connection) = true := by
  unfold Holds.inContext
  cases script.outputIn context <;> simp

/-- For every query, context and observed output without rows in some result (an empty
result, an error or an unmodeled stop), the real-context assertion does not hold.
Proof sketch: the observed output is unique, so its failing row test refutes the iff form. -/
theorem Holds.inContext_not {script : Script} {context : ExecutionContext}
    {query : script.isQuery = true} {output : Output} (observed : script.outputIn context = some output)
    (noRows : output.hasRows ((send script).firstPermits
        context.clock context.index context.connection) = false) :
    ¬ Holds.inContext script context query := by
  rw [Holds.inContext_iff]
  rintro ⟨seen, same, rows⟩
  rw [observed] at same
  cases same
  simp_all

/-- For every query and database, the default assertion at the default observation context of
the database is {name}`Holds`. The observation inputs are the same: no clock, unknown counters,
foreign keys off and no open transaction. Proof sketch: both read the output of the query on the
database ({name}`Script.outputOn_eq_outputIn`, {name}`Script.returnsResult_iff_outputOn`). -/
theorem Holds.inContext_observation_iff (script : Script) (db : Database) (query : script.isQuery = true) :
    Holds.inContext script db.raw.observationContext query ↔ Holds script db query := by
  rw [Holds.inContext_iff, Holds, Script.returnsResult_iff_outputOn query, ← Script.outputOn_eq_outputIn]
  simp [Output.hasRows_iff_returnsResult, Database.Raw.observationContext]

/-- For every query, context and bundled database that has the database the context sees, the
default assertion at the context equals {name}`Holds` on that database. The context's clock,
index, counters, settings, trace and open transaction do not matter. Proof sketch: after
replacing the database, both sides unfold to the run from its idle connection. -/
theorem Holds.reached_iff_holds (script : Script) (context : ExecutionContext) (db : Database)
    (query : script.isQuery = true) (sees : db.raw = context.connection.state.database) :
    Holds.reached script context query ↔ Holds script db query := by
  cases db with
  | mk raw valid =>
    simp only [] at sees
    subst sees
    exact Holds.inContext_observation_iff script ⟨_, valid⟩ query

/-- For every query, context and proof that the database the context sees is valid, the
default assertion at the context equals {name}`Holds` on that database as a bundled
database. For the final context of a fresh run, {name}`ExecutionContext.initial_finish_valid`
gives the proof, so no runtime validity test is needed. Proof sketch: the bundled database has
the visible database as its model database. -/
theorem Holds.reached_iff_holds_of_valid (script : Script) (context : ExecutionContext)
    (query : script.isQuery = true) (valid : context.connection.state.database.Valid Profile.pinned) :
    Holds.reached script context query ↔
      Holds script ⟨context.connection.state.database, valid⟩ query :=
  Holds.reached_iff_holds script context ⟨_, valid⟩ query rfl

/-- For every query, bundled database and environment, the default assertion at the initial
context of a fresh run is {name}`Holds` on the starting database. The environment's clock and
counters do not matter. Proof sketch: the initial context sees the starting database. -/
theorem Holds.reached_initial (script : Script) (db : Database) (env : Env)
    (query : script.isQuery = true) :
    Holds.reached script (ExecutionContext.initial db env) query ↔ Holds script db query :=
  Holds.reached_iff_holds script _ db query rfl

/-!
When the real-context observation ({lit}`Script.outputIn`) equals the default observation. The
bridge compares observations over equal databases when each output equals that of the same query
and the query reads no clock or counter. Successful resolution can supply the two output equations
through {lit}`Script.outputIn_resolved`.
-/

/-- For a script beginning with a successfully resolved statement of any kind, its observed
output is the resolved statement's output on the observation connection, at its clock and
index. Proof sketch: take the first step output and substitute the resolution. -/
theorem Script.outputIn_resolved (script : Script) (context : ExecutionContext) (statement : Syntax.Statement)
    (parameters : List Value) (rest : List (Syntax.Statement × List Value))
    (kind : Resolved.Statement) (after : ResolveState)
    (head : script.statements = (statement, parameters) :: rest)
    (resolved : resolveStatement runContext context.connection.resolveState statement =
      .ok (kind, after)) :
    script.outputIn context = some (resolvedStepOutput context.clock context.index context.connection
      parameters kind) := by
  unfold Script.outputIn
  rw [head, runScriptFrom_head_cons, runScriptStep_output, resolved]

/-- For every script and two contexts at which the script has the output of the same query, if the query reads no clock and no counter, and the two contexts see the same
database, then the two real-context outputs are equal. The contexts may differ in clock, index,
counters, settings, trace and open transaction, subject to the two output equations.
This is not true for every read-only query: a clock read, a counter read or a pragma setting
can differ between the contexts. Proof sketch: both outputs unfold to the resolved statement's
output; a statement without a clock read takes the clock value 0 in every context, and then the
output of a query without counter reads depends only on the database
({name}`resolvedStepOutput_query`). -/
theorem Script.outputIn_eq_of_independent (script : Script) (first second : ExecutionContext)
    (parameters : List Value) (query : Resolved.Query) (subqueries : List Resolved.Query)
    (firstOutput : script.outputIn first = some (resolvedStepOutput first.clock first.index first.connection
      parameters (.query query subqueries)))
    (secondOutput : script.outputIn second = some (resolvedStepOutput second.clock second.index second.connection
      parameters (.query query subqueries)))
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (noCounters : (Resolved.Statement.query query subqueries).counterReads = [])
    (sameDatabase : first.connection.state.database = second.connection.state.database) :
    script.outputIn first = script.outputIn second := by
  have clockFree : ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      resolvedStepOutput clock index connection parameters (.query query subqueries) =
        resolvedStepOutput none index connection parameters (.query query subqueries) := by
    intro clock index connection
    simp [resolvedStepOutput, statementClock, noClock]
  rw [firstOutput, secondOutput,
    clockFree first.clock first.index first.connection, clockFree second.clock second.index second.connection,
    resolvedStepOutput_query first.index first.connection parameters query subqueries noClock
      (by simp [noCounters, Counters.firstUnknown]),
    resolvedStepOutput_query second.index second.connection parameters query subqueries noClock
      (by simp [noCounters, Counters.firstUnknown])]
  simp [noCounters, sameDatabase]

/-- Equal optional outputs have equal row tests if their predicates agree at a permitted
output. Proof sketch: each other output computes the test from its data. -/
private theorem observedRows_eq (out : Option Output) (left right : Bags.Ranked (List Value) → Prop)
    (same : ∀ r, out = some (.permitted r) → left = right) :
    out.any (·.hasRows left) = out.any (·.hasRows right) := by
  cases out with
  | none => rfl
  | some output =>
    cases output with
    | permitted r => rw [same r rfl]
    | rows _ | oneOf _ | error _ | done _ | unmodeled _ => rfl

/-- For every query script and context as in {name}`Script.outputIn_eq_of_independent`:
if both observed outputs equal the output of the same query at their connections, and the query
reads no clock and no counter, the real-context assertion equals the default assertion provided
the two meanings agree when the observation gives a permitted output.
The two observations can still differ for another query on the same context. Proof sketch:
apply the output equality to the context and its default observation, which see the same database. -/
theorem Holds.inContext_iff_reached (script : Script) (context : ExecutionContext)
    (query : script.isQuery = true) (parameters : List Value) (resolvedQuery : Resolved.Query) (subqueries : List Resolved.Query)
    (here : script.outputIn context = some (resolvedStepOutput context.clock context.index context.connection
      parameters (.query resolvedQuery subqueries)))
    (byDefault : script.outputIn context.defaultObservation = some (resolvedStepOutput context.defaultObservation.clock
      context.defaultObservation.index context.defaultObservation.connection parameters (.query resolvedQuery subqueries)))
    (noClock : (Resolved.Statement.query resolvedQuery subqueries).readsClock = false)
    (noCounters : (Resolved.Statement.query resolvedQuery subqueries).counterReads = [])
    (meanings : ∀ r, script.outputIn context = some (.permitted r) →
      (send script).firstPermits context.clock context.index context.connection =
        (send script).firstPermits context.defaultObservation.clock context.defaultObservation.index
          context.defaultObservation.connection) :
    Holds.inContext script context query ↔ Holds.reached script context query := by
  unfold Holds.inContext Holds.reached Holds.inContext
  have outputs := Script.outputIn_eq_of_independent script context
      context.defaultObservation parameters
    resolvedQuery subqueries here byDefault noClock noCounters rfl
  rw [← outputs, observedRows_eq _ _ _ meanings]

end Belay.Sqlite
