import Belay.Sqlite.Claims.FreshSuccess

set_option doc.verso true

namespace Belay.Sqlite
section
open Std.Do Model

/-- A fact about an execution context, for the precondition and postcondition of an ordinary
Std.Do triple about {name}`Sql` programs. It is a function from the full context (clock, next
statement index, connection and trace) to a proposition. Use {lit}`⌜p⌝` for a plain Lean
proposition {lit}`p`. -/
abbrev ContextAssertion : Type := Assertion (.arg ExecutionContext .pure)

/-- {lit}`holds q`: the query {lit}`q` holds on the database that the context sees, with the
default observation of {name}`Holds` ({name}`Holds.reached`): no clock, unknown counters,
foreign keys off, no open transaction. The query must be one read-only statement, which the term
checks where it is written. It holds in an ordinary triple at every context, not only at a fresh
start; it states nothing about the actual clock, counters or settings. Use
{lit}`holdsInContext` for those.
The assertion reduces to the row claim at the default observation. -/
abbrev holds (script : Script) (query : script.isQuery = true := by check_query) :
    ContextAssertion :=
  fun context => ⌜Holds.reached script context query⌝

/-- {lit}`holdsInContext q`: the query {lit}`q` holds when it runs from the context
({name}`Holds.inContext`), with the actual clock at the next statement index, the actual
counters, settings and open transaction. Observing runs nothing, so the context keeps its index
and trace. A query that reads a clock or counter that the context lacks does not hold.
The assertion reduces to the row claim at the given context. -/
abbrev holdsInContext (script : Script) (query : script.isQuery = true := by check_query) :
    ContextAssertion :=
  fun context => ⌜Holds.inContext script context query⌝

/-- The conditional postcondition for a program with a value: the assertion on the value and
final context is required only when the whole trace is error-free. The whole trace includes
the outputs before the program, so a modeled error in the prefix of an ordinary context removes
the obligation. Every branch must still remain modeled: an unmodeled stop is never excused.
Use {lit}`ifOk` when the assertion does not use the value.
The postcondition reduces to a pure assertion at the final context. -/
abbrev ifOkWith {α : Type} (post : α → ContextAssertion) :
    PostCond α (.arg ExecutionContext .pure) :=
  ⇓ value context => ⌜List.allOk context.outputs = true → (post value context).down⌝

/-- The total postcondition for a program with a value: the whole trace must be error-free and
the assertion must hold on the value and final context. The whole trace includes the outputs
before the program, so a modeled error in the prefix of an ordinary context makes it false.
Every branch must remain modeled. Use {lit}`andOk` when the assertion does not use the value.
The postcondition reduces to a pure assertion at the final context. -/
abbrev andOkWith {α : Type} (post : α → ContextAssertion) :
    PostCond α (.arg ExecutionContext .pure) :=
  ⇓ value context => ⌜List.allOk context.outputs = true ∧ (post value context).down⌝

/-- {lit}`ifOk P`: the conditional postcondition for the assertion {lit}`P`, which does not use
the returned value ({name}`ifOkWith`). For a fresh run, it requires {lit}`P` when no modeled SQL
error occurred. Use it when a failed statement is not a failure of the claim.
The postcondition ignores the returned value. -/
abbrev ifOk {α : Type} (post : ContextAssertion) : PostCond α (.arg ExecutionContext .pure) :=
  ifOkWith fun _ => post

/-- {lit}`andOk P`: the total postcondition for the assertion {lit}`P`, which does not use the
returned value ({name}`andOkWith`). For a fresh run, it requires {lit}`P` and that no modeled SQL
error occurred. {lit}`andOk ⌜True⌝` states success.
The postcondition ignores the returned value. -/
abbrev andOk {α : Type} (post : ContextAssertion) : PostCond α (.arg ExecutionContext .pure) :=
  andOkWith fun _ => post

/-- For every program, precondition and value-aware assertion, the ordinary triple with
{name}`ifOkWith` holds exactly when, at every context that satisfies the precondition,
{name}`Sql.ifOk` of the program holds for the assertion. Proof sketch: both sides unfold to the
same branch check. -/
theorem triple_ifOkWith_iff {α : Type} (program : Sql α) (pre : ContextAssertion)
    (post : α → ContextAssertion) :
    ⦃pre⦄ program ⦃ifOkWith post⦄ ↔
      ∀ context, (pre context).down → program.ifOk (fun value final => (post value final).down) context :=
  Iff.rfl

/-- For every program, precondition and value-aware assertion, the ordinary triple with
{name}`andOkWith` holds exactly when, at every context that satisfies the precondition,
{name}`Sql.andOk` of the program holds for the assertion. Proof sketch: both sides unfold to the
same branch check. -/
theorem triple_andOkWith_iff {α : Type} (program : Sql α) (pre : ContextAssertion)
    (post : α → ContextAssertion) :
    ⦃pre⦄ program ⦃andOkWith post⦄ ↔
      ∀ context, (pre context).down → program.andOk (fun value final => (post value final).down) context :=
  Iff.rfl

/-- The fresh-run triple of a standard postcondition: for each admitted database satisfying the
precondition and each complete environment, every branch from the initial context returns a
value and a reached context that satisfy the postcondition. The postcondition cannot name the
captured database or environment; use {name}`FreshTriple` for that. This is the form that
the {lit}`ensures` notation elaborates to. -/
def FreshEnsures {α : Type} (program : Sql α) (pre : Database → Prop)
    (post : PostCond α (.arg ExecutionContext .pure)) : Prop :=
  FreshTriple program pre fun _ _ value final => (post.1 value final).down

/-- For every program, precondition and value-aware assertion, a fresh run with
{name}`andOkWith` holds exactly when {name}`Sql.andOk` holds at every initial context of an
admitted database and a complete environment. Proof sketch: both sides unfold to the same check. -/
theorem FreshEnsures.andOkWith_iff {α : Type} (program : Sql α) (pre : Database → Prop)
    (post : α → ContextAssertion) : FreshEnsures program pre (andOkWith post) ↔
      ∀ db, pre db → ∀ env : Env, env.Complete →
        program.andOk (fun value final => (post value final).down) (ExecutionContext.initial db env) :=
  Iff.rfl

/-- For every program, precondition and value-aware assertion, a fresh run with
{name}`ifOkWith` holds exactly when {name}`Sql.ifOk` holds at every initial context of an
admitted database and a complete environment. The empty initial trace is error-free, so the
property is required whenever no error occurs in the run. Proof sketch: both sides unfold to the
same check. -/
theorem FreshEnsures.ifOkWith_iff {α : Type} (program : Sql α) (pre : Database → Prop)
    (post : α → ContextAssertion) : FreshEnsures program pre (ifOkWith post) ↔
      ∀ db, pre db → ∀ env : Env, env.Complete →
        program.ifOk (fun value final => (post value final).down) (ExecutionContext.initial db env) :=
  Iff.rfl

/-- For every script or program and database predicate, success over all admitted databases and
complete environments ({name}`Succeeds`) is the fresh run with {lit}`andOk ⌜True⌝`. Both sides
quantify the same databases and complete environments, and keep the raw and every concrete
{name}`Output.oneOf` continuation. Proof sketch: {name}`Sql.andOk_complete_iff`. -/
theorem Succeeds.iff_ensures {σ α : Type} [Runnable σ α] (program : σ) (pre : Database → Prop) :
    Succeeds program pre ↔ FreshEnsures (Runnable.toSql program) pre (andOk ⌜True⌝) :=
  (show Succeeds program pre ↔ Succeeds (Runnable.toSql program) pre from Iff.rfl).trans
    (Sql.andOk_complete_iff (Runnable.toSql program) pre).symm

/-- The conditional postcondition {name}`ifOkWith` at a value and a context is decidable when its
assertion is: it holds exactly when the trace has an error or the assertion holds. With this instance
and {name}`Sql.decidableCheck`, {lit}`decide` can check a fresh-run claim about a finite program. -/
instance ifOkWithDecidable {α : Type} (post : α → ContextAssertion) (value : α) (context : ExecutionContext)
    [Decidable (post value context).down] :
    Decidable (((ifOkWith post).1 value context).down) :=
  inferInstanceAs (Decidable (List.allOk context.outputs = true → (post value context).down))

/-- The total postcondition {name}`andOkWith` at a value and a context is decidable when its assertion
is: it holds exactly when the trace has no error and the assertion holds. -/
instance andOkWithDecidable {α : Type} (post : α → ContextAssertion) (value : α) (context : ExecutionContext)
    [Decidable (post value context).down] :
    Decidable (((andOkWith post).1 value context).down) :=
  inferInstanceAs (Decidable (List.allOk context.outputs = true ∧ (post value context).down))

/-- The conditional postcondition {name}`ifOk` at a value and a context is decidable when its assertion
is, as {name}`ifOkWithDecidable` says for an assertion that ignores the value. -/
instance ifOkDecidable {α : Type} (post : ContextAssertion) (value : α) (context : ExecutionContext)
    [Decidable (post context).down] :
    Decidable (((ifOk post : PostCond α (.arg ExecutionContext .pure)).1 value context).down) :=
  inferInstanceAs (Decidable (List.allOk context.outputs = true → (post context).down))

/-- The total postcondition {name}`andOk` at a value and a context is decidable when its assertion is,
as {name}`andOkWithDecidable` says for an assertion that ignores the value. -/
instance andOkDecidable {α : Type} (post : ContextAssertion) (value : α) (context : ExecutionContext)
    [Decidable (post context).down] :
    Decidable (((andOk post : PostCond α (.arg ExecutionContext .pure)).1 value context).down) :=
  inferInstanceAs (Decidable (List.allOk context.outputs = true ∧ (post context).down))

end

open Lean Elab Term

/-!
Assertions on execution contexts for Std.Do triples about {lit}`Sql` programs. {lit}`holds` is the
default query assertion and {lit}`holdsInContext` the real-context one. {lit}`ifOk` and
{lit}`andOk` are the conditional and the total error policies as postconditions, and
{lit}`FreshEnsures` is the fresh-run claim of such a postcondition. Each equals the corresponding
{lit}`Sql.ifOk`, {lit}`Sql.andOk` or {lit}`FreshTriple` statement, so the notation adds no new
semantics.
-/

section
open Std.Do

/-- A plain assertion {lit}`⌜claim⌝` is decidable when its proposition is: the assertion holds exactly when
the proposition holds. -/
instance assertionPureDecidable (claim : Prop) [Decidable claim] :
    Decidable (ULift.down (SPred.pure claim : SPred PostShape.pure.args)) :=
  inferInstanceAs (Decidable claim)

end

/-!
The {lit}`program ensures post` notation for fresh-run claims. It elaborates to
{lit}`FreshEnsures` over the program and checks the optional {lit}`where` query at its own source
position. It adds no semantics: the claim is the public primitive.
-/

/-- {lit}`program ensures post` is the fresh-run claim {name}`FreshEnsures` for every admitted
database. The program is a {name}`Sql` program or a script. The postcondition is a standard
Std.Do postcondition, for example {lit}`ifOk (holds (sql r"SELECT 1"))`,
{lit}`andOk ⌜True⌝` or {lit}`⇓ value => ...`. -/
syntax:20 (name := freshEnsuresTerm) term:21 " ensures " term:21 : term

/-- {lit}`program ensures post where query` restricts the fresh-run claim to the databases on
which the query {name}`Holds` with its default observation. The query must be exactly one
read-only statement, which the term checks at the query's source. -/
syntax:20 (name := freshEnsuresWhereTerm) term:21 " ensures " term:21 " where " term:21 : term

/-- Elaborate both forms to {name}`FreshEnsures`, with the always-true predicate or
{name}`Holds` as the database predicate. The generated query check uses the query's source
position, so an invalid query points to its text. -/
@[term_elab freshEnsuresTerm, term_elab freshEnsuresWhereTerm]
def elabFreshEnsures : TermElab := fun term expectedType => do
  match term with
  | `($program ensures $post where $guard) =>
    let guarded ← withRef guard `(by check_query)
    elabTerm (← `(FreshEnsures (Runnable.toSql $program) (fun db => Holds $guard db $guarded) $post)) expectedType
  | `($program ensures $post) =>
    elabTerm (← `(FreshEnsures (Runnable.toSql $program) (fun _ => True) $post)) expectedType
  | _ => throwUnsupportedSyntax

section
open Std.Do Model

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

end

/-!
The {lit}`program ensuresFrom start => post` notation for fresh-run claims that compare the reached
database with the captured start (ADR 0017, S6). It elaborates to {lit}`FreshEnsuresFrom` and adds no
semantics. The name {lit}`start` is the database that the run starts from, for the postcondition
{lit}`post`, in which a query may name the schema {lit}`before` through {lit}`holdsSince`.
-/

/-- {lit}`program ensuresFrom start => post` is the fresh-run claim {name}`FreshEnsuresFrom` for every
admitted database {lit}`start`. The postcondition {lit}`post` may use {lit}`start`, for example
{lit}`ifOk (holdsSince start (sql r"SELECT 1 FROM before.t"))`. -/
syntax:20 (name := freshEnsuresFromTerm) term:21 " ensuresFrom " ident " => " term:21 : term

/-- {lit}`program ensuresFrom start => post where query` restricts the claim to the databases on which
the one-state query {name}`Holds` with its default observation. The guard cannot name {lit}`before`, which
the check of its query refuses. -/
syntax:20 (name := freshEnsuresFromWhereTerm) term:21 " ensuresFrom " ident " => " term:21 " where " term:21 : term

/-- Elaborate both forms to {name}`FreshEnsuresFrom`, with the always-true predicate or {name}`Holds` as
the database predicate. The generated query check uses the source position of the guard. -/
@[term_elab freshEnsuresFromTerm, term_elab freshEnsuresFromWhereTerm]
def elabFreshEnsuresFrom : TermElab := fun term expectedType => do
  match term with
  | `($program ensuresFrom $start => $post where $guard) =>
    let guarded ← withRef guard `(by check_query)
    elabTerm (← `(FreshEnsuresFrom (Runnable.toSql $program) (fun db => Holds $guard db $guarded)
      (fun $start => $post))) expectedType
  | `($program ensuresFrom $start => $post) =>
    elabTerm (← `(FreshEnsuresFrom (Runnable.toSql $program) (fun _ => True) (fun $start => $post))) expectedType
  | _ => throwUnsupportedSyntax

end Belay.Sqlite
