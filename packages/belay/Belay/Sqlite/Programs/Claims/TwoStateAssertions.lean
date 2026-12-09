import Belay.Sqlite.Programs.Claims.AssertionTerms
import Belay.Sqlite.Programs.Scripts.TwoStateObservation
import Belay.Sqlite.Programs.Claims.QuerySuccess

set_option doc.verso true

/-!
Two-state query assertions (ADR 0017, S6). A query that names the schema {lit}`before`, as in
{lit}`sql r"SELECT a FROM before.t"`, reads the initial database of a run. The one-state assertions
({lit}`Holds`, {lit}`holds`, {lit}`holdsInContext`) refuse such a query, because they have no initial
database. The two-state assertions here take the initial database as an argument, so a claim can
compare the reached database with its start. They share the evaluator of the model with the
one-state assertions ({name}`Belay.Sqlite.Model.observeTwoState`); no string replacement implements
{lit}`before`.

* {lit}`Holds.inContextSince` observes the query with the clock, next statement index and
  connection of a context, as {lit}`Holds.inContext` does.
* {lit}`Holds.reachedSince` observes the query with the default observation of the database that a
  context sees, as {lit}`Holds.reached` does.
* {lit}`holdsSince` and {lit}`holdsInContextSince` are the matching assertions on contexts.
* {lit}`FreshEnsuresFrom` is the fresh-run claim whose postcondition may name the captured start.
-/

namespace Belay.Sqlite
open Std.Do Model

/-- The output of a script of one query statement over the fixed initial database {lit}`initial` and the
connection of a context, at the clock and the statement index of the context. A script that is not
exactly one query is {name}`Output.unmodeled`. The observation runs nothing: it changes no database.
With index zero and the clock {lit}`none` it is {name}`Script.observeTwoState`. -/
def Script.observeTwoStateIn (script : Script) (initial : Database.Raw) (context : ExecutionContext) : Output :=
  match script.statements with
  | [(statement, parameters)] =>
    match statement.asQuery? with
    | some (query, subqueries) =>
      Model.observeTwoState runContext context.clock context.index initial context.connection parameters query subqueries
    | none => .unmodeled "A two-state observation reads one SELECT statement; remove the other kind of statement"
  | _ => .unmodeled "A two-state observation reads one SELECT statement; give exactly one statement"

/-- For every script, initial database, connection and clock, {name}`Script.observeTwoState` is the
observation in the context of that clock, index zero and that connection. Proof sketch: both
definitions match the script in the same way and pass index zero. -/
theorem Script.observeTwoState_eq_in (script : Script) (initial : Database.Raw) (connection : Connection)
    (clock : Option Clock) :
    script.observeTwoState initial connection clock = script.observeTwoStateIn initial ⟨clock, 0, connection, []⟩ := by
  unfold Script.observeTwoState Script.observeTwoStateIn
  rfl

/-- The predicate for a ranked result at a two-state observation has two cases.

* A script without a schema name uses {name}`Sql.firstPermits` at the supplied context.
* A script with a schema name must contain one query with its parameters. The query must
  resolve against the initial and reached catalogs, and its statement clock must have a value.
  The resolved statement must admit the result under {name}`Resolved.Statement.MeaningPermits`
  with that clock value, the counters, parameters, reached database and initial database.

Every other case with a schema name admits no result. Use this predicate with the raw output
of {name}`Script.observeTwoStateIn` when a source can read the initial database. -/
def Script.twoStatePermits (script : Script) (initial : Database.Raw)
    (context : ExecutionContext) : Bags.Ranked (List Value) → Prop :=
  if !script.namesSchema then
    (send script).firstPermits context.clock context.index context.connection
  else
    match script.statements with
    | [(statement, parameters)] => fun result => ∃ query nested resolved catalog value,
        statement.asQuery? = some (query, nested) ∧
        resolveTwoState runContext initial.catalog context.connection.state.database.catalog
          query nested = .ok (resolved, catalog) ∧
        statementClock context.clock context.index resolved = some value ∧
        resolved.MeaningPermits value context.connection.state.counters parameters
          context.connection.state.database result (some initial)
    | _ => fun _ => False

/-- The real-context two-state assertion: the single query gives at least one row, for every result that
SQLite may give for it, when it runs from the context over the initial database {lit}`initial`. A source
{lit}`before.t` reads the table {lit}`t` of {lit}`initial`; every other source reads the database of the
context's connection, with the actual clock at the context's next statement index, the counters, the
settings and the open transaction. For rows, the result must have a row. A listed choice must
be nonempty with a row in each member. At a permitted output, the sample and each result admitted by
{name}`Script.twoStatePermits` must have a row. Every other output gives false.
The initial database is a plain argument, so the claim can use any database as the start. -/
def Holds.inContextSince (script : Script) (initial : Database) (context : ExecutionContext)
    (_query : script.isQuery = true := by check_two_state_query) : Prop :=
  (script.observeTwoStateIn initial.raw context).hasRows
      (script.twoStatePermits initial.raw context) = true

noncomputable instance (script : Script) (initial : Database) (context : ExecutionContext)
    (query : script.isQuery = true) :
    Decidable (Holds.inContextSince script initial context query) :=
  inferInstanceAs (Decidable (_ = true))

/-- The default two-state assertion at a context: the query gives rows over the initial database
{lit}`initial` and the database that the context's connection sees, observed with the default
observation of that database ({name}`ExecutionContext.defaultObservation`): no clock, unknown counters,
foreign keys off and no open transaction. The default observation inputs are documented in
{name}`Holds.reached`. -/
def Holds.reachedSince (script : Script) (initial : Database) (context : ExecutionContext)
    (query : script.isQuery = true := by check_two_state_query) : Prop :=
  Holds.inContextSince script initial context.defaultObservation query

noncomputable instance (script : Script) (initial : Database) (context : ExecutionContext)
    (query : script.isQuery = true) :
    Decidable (Holds.reachedSince script initial context query) :=
  inferInstanceAs (Decidable (Holds.inContextSince script initial context.defaultObservation query))

/-- {lit}`holdsSince start q`: the query {lit}`q` gives rows over the initial database {lit}`start` and the
database that the context sees, with the default observation ({name}`Holds.reachedSince`). The query
may name the schema {lit}`before`. It holds in an ordinary triple at every context; to name the start of a
fresh run use {lit}`FreshEnsuresFrom`.
The assertion reduces to the row claim at the default observation. -/
abbrev holdsSince (start : Database) (script : Script)
    (query : script.isQuery = true := by check_two_state_query) : ContextAssertion :=
  fun context => ⌜Holds.reachedSince script start context query⌝

/-- {lit}`holdsInContextSince start q`: the query {lit}`q` gives rows over the initial database
{lit}`start` when it runs from the context ({name}`Holds.inContextSince`), with the actual clock,
counters, settings and open transaction.
The assertion reduces to the row claim at the given context. -/
abbrev holdsInContextSince (start : Database) (script : Script)
    (query : script.isQuery = true := by check_two_state_query) : ContextAssertion :=
  fun context => ⌜Holds.inContextSince script start context query⌝

/-- For every query that is a {lit}`SELECT` and names no schema, every initial database and every context,
the two-state assertion in the context is the one-state assertion {name}`Holds.inContext`. In plain words:
without a {lit}`before` source the initial database is not read, so a two-state assertion extends the
one-state one. Proof sketch: the query has one statement; {name}`Script.observeTwoState_ordinary` and the
definition of the run from a context give the same output. -/
theorem Holds.inContextSince_iff_inContext (script : Script) (initial : Database) (context : ExecutionContext)
    (query : script.isQuery = true) (select : script.isSelect = true) (plain : script.namesSchema = false) :
    Holds.inContextSince script initial context query ↔ Holds.inContext script context query := by
  obtain ⟨statement, values, one⟩ := Script.singleton_of_isQuery query
  unfold Holds.inContextSince Holds.inContext Script.observeTwoStateIn Script.outputIn
  simp only [Script.twoStatePermits, plain, Bool.not_false, ↓reduceIte]
  rw [one]
  cases found : statement.asQuery? with
  | none => simp [Script.isSelect, one, found] at select
  | some pair =>
    obtain ⟨q, subs⟩ := pair
    simp only [Script.namesSchema, one, found] at plain
    simp only [found]
    rw [observeTwoState_ordinary runContext context.clock context.index initial.raw context.connection values statement q subs found plain]
    cases step : runScriptStep runContext context.clock context.index context.connection statement values <;>
      simp [runScriptFrom, step, RunStep.output]

/-- For every query that is a {lit}`SELECT` and names no schema, every initial database and every
context, the default two-state assertion is the one-state assertion {name}`Holds.reached`. A read of a
{lit}`PRAGMA` is not covered: the two-state observation does not model it. Proof sketch:
{name}`Holds.inContextSince_iff_inContext` at the default observation. -/
theorem Holds.reachedSince_iff_reached (script : Script) (initial : Database) (context : ExecutionContext)
    (query : script.isQuery = true) (select : script.isSelect = true) (plain : script.namesSchema = false) :
    Holds.reachedSince script initial context query ↔ Holds.reached script context query :=
  Holds.inContextSince_iff_inContext script initial _ query select plain

/-- The fresh-run claim whose postcondition may name the captured start: for each admitted database
satisfying the precondition and each complete environment, every branch from the initial context returns
a value and a reached context that satisfy the postcondition {lit}`post start`. The start is the
database of the initial context. It is the claim {name}`FreshEnsures` when the postcondition ignores the
start ({lit}`FreshEnsuresFrom.iff_ensures`). -/
def FreshEnsuresFrom {α : Type} (program : Sql α) (pre : Database → Prop)
    (post : Database → PostCond α (.arg ExecutionContext .pure)) : Prop :=
  FreshTriple program pre fun start _ value final => ((post start).1 value final).down

/-- For every program, precondition and postcondition, the claim that ignores the start is the fresh-run
claim {name}`FreshEnsures`. Proof sketch: both unfold to the same fresh triple. -/
theorem FreshEnsuresFrom.iff_ensures {α : Type} (program : Sql α) (pre : Database → Prop)
    (post : PostCond α (.arg ExecutionContext .pure)) :
    FreshEnsuresFrom program pre (fun _ => post) ↔ FreshEnsures program pre post := Iff.rfl

/-- For every program, precondition and assertion on the start, the fresh-run claim with {name}`ifOk` of that
assertion holds exactly when {name}`Sql.ifOk` holds at the initial context of every admitted database that satisfies
the precondition and every complete environment, for the assertion with that database as the start. In plain words:
the claim requires the assertion, with the captured start, whenever no modeled SQL error occurs. Proof sketch: both
sides unfold to the same check. -/
theorem FreshEnsuresFrom.ifOk_iff {α : Type} (program : Sql α) (pre : Database → Prop)
    (post : Database → ContextAssertion) :
    FreshEnsuresFrom program pre (fun start => ifOk (post start)) ↔
      ∀ db, pre db → ∀ env : Env, env.Complete →
        program.ifOk (fun _ final => (post db final).down) (ExecutionContext.initial db env) :=
  Iff.rfl

end Belay.Sqlite
