module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec
public import Belay.Sqlite.Model.Resolution.Select.SelectStatementLaws
import Belay.Sqlite.Model.Query.Eval.TwoStateResultsLaws
import Belay.Sqlite.Model.Query.Steps.ListingAgreementLaws
import Belay.Sqlite.Model.Query.Steps.PermittedLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Proves that unused initial database state does not affect statement results. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, values, statement, database and two optional initial databases,
a statement with no source in the initial database has the same run whichever initial database is given
({name}`runStatement`). Proof sketch: a query runs by {name}`Resolved.Query.runOn_initial_irrelevant`; every other
statement does not use the initial database. -/
theorem runStatement_initial_irrelevant (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) (database : Database) (first second : Option Database)
    (plain : statement.readsInitial = false) :
    runStatement clock counters parameters statement database first =
      runStatement clock counters parameters statement database second := by
  cases statement
  case query query subqueries =>
    obtain ⟨own, nested⟩ := Resolved.Statement.readsInitial_query plain
    simp only [runStatement, query.described_initial_irrelevant clock counters parameters database
      subqueries first second own nested, Resolved.Query.runOn_initial_irrelevant query
      clock counters parameters database
      subqueries first second own nested, Resolved.statementContext_agrees clock counters parameters
        database
      database subqueries first second fun other member =>
        Resolved.Query.Agrees.of_noInitial database first second other (nested other member),
      query.nestedAnswer_agrees subqueries _
        (Resolved.Query.Agrees.of_noInitial database first second query own)
        (fun other h => Resolved.Query.Agrees.of_noInitial database first second other (nested other
          h))]
  all_goals rfl

/-! Source agreement ({lit}`Query/Steps/SourceOccurrenceAgreementLaws.lean`) lifted from the
query to the statement and to its output (ADR 0017, S6): the run, the results that SQLite may
give and the output of a resolved statement do not depend on the initial database when the statement
has no source in it. A statement that is not a query ignores the initial database. -/

/-- For every state, clock value, values, statement and two optional initial databases, a statement with no
source in the initial database has the same run on the state whichever initial database is given
({name}`SqlState.statementRun`). Proof sketch: the run is {name}`runStatement` on the database of the state, which is
the same by {name}`runStatement_initial_irrelevant`. -/
theorem SqlState.statementRun_initial_irrelevant (state : SqlState) (clock : Int) (parameters : List Value)
    (statement : Resolved.Statement) (first second : Option Database) (plain : statement.readsInitial = false) :
    SqlState.statementRun state clock parameters statement first = SqlState.statementRun state clock parameters statement second := by
  unfold SqlState.statementRun
  rw [runStatement_initial_irrelevant _ _ parameters statement _ first second plain]

/-- For every clock value, values, statement, state, transition and two optional initial databases, a
statement with no source in the initial database has the same results that SQLite may give whichever
initial database is given ({name}`possibleOutput`). Proof sketch: for a query with a transition that runs, the result
is {name}`Resolved.Query.possibleOn_initial_irrelevant`; the other cases of the statement and transition do not
mention the initial database. -/
theorem possibleOutput_initial_irrelevant (clock : Int) (parameters : List Value) (statement : Resolved.Statement)
    (before : SqlState) (transition : SqlTransition) (first second : Option Database)
    (plain : statement.readsInitial = false) :
    possibleOutput clock parameters statement before transition first =
      possibleOutput clock parameters statement before transition second := by
  cases statement
  case query query subqueries =>
    obtain ⟨own, nested⟩ := Resolved.Statement.readsInitial_query plain
    cases transition
    · simp only [possibleOutput]
      exact Resolved.Query.possibleOn_initial_irrelevant query clock _ parameters before.database subqueries first second
        own nested
    · rfl
  all_goals rfl

/-- For every clock value, values, statement, state, run, transition and two optional initial databases, a
statement with no source in the initial database has the same output whichever initial database is given
({name}`Output.ofStep`). Proof sketch: the output is built from {name}`possibleOutput`, which is the same by
{name}`possibleOutput_initial_irrelevant`, and from {name}`Resolved.Query.permittedOn`, which is the
same by {name}`Resolved.Query.permittedOn_agrees`. -/
theorem Output.ofStep_initial_irrelevant (clock : Int) (parameters : List Value) (statement : Resolved.Statement)
    (before : SqlState) (run : StatementRun) (transition : SqlTransition) (first second : Option Database)
    (plain : statement.readsInitial = false) :
    Output.ofStep clock parameters statement before run transition first =
      Output.ofStep clock parameters statement before run transition second := by
  unfold Output.ofStep
  rw [possibleOutput_initial_irrelevant clock parameters statement before transition first second plain]
  cases statement
  case query query subqueries =>
    obtain ⟨own, nested⟩ := Resolved.Statement.readsInitial_query plain
    simp only [Resolved.Query.permittedOn_agrees query clock _ parameters before.database
      before.database subqueries first second
      (Resolved.Query.Agrees.of_noInitial before.database first second query own)
      (fun other member => Resolved.Query.Agrees.of_noInitial before.database first second other
        (nested other member))]
  all_goals rfl

/-- For every clock, index, connection, values, resolved statement and two optional initial databases, a
statement with no source in the initial database has the same output whichever initial database is given
({name}`resolvedStepOutput`). In plain words: the output of a statement that does not read the initial origin
is independent of the initial database that is supplied, and the same as with none. Proof sketch: the
run and the output depend on the initial database only through the laws above. -/
theorem resolvedStepOutput_initial_irrelevant (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) (resolved : Resolved.Statement) (first second : Option Database)
    (plain : resolved.readsInitial = false) :
    resolvedStepOutput clock index connection parameters resolved first =
      resolvedStepOutput clock index connection parameters resolved second := by
  unfold resolvedStepOutput
  cases statementClock clock index resolved with
  | none => rfl
  | some value =>
    simp only []
    cases connection.state.counters.firstUnknown resolved.counterReads with
    | some kind => rfl
    | none =>
      simp only []
      rw [SqlState.statementRun_initial_irrelevant _ _ _ _ first second plain,
        Output.ofStep_initial_irrelevant _ _ _ _ _ _ first second plain]

/-! The observation of a read-only query over two fixed databases (ADR 0017, S6): the current
database of a connection and the initial database, which the query names with the schema
{lit}`before`, as in {lit}`SELECT t.a FROM before.t`. The initial database is an argument of the
observation and is never changed by it; the connection is the one that the modeled statements ran
on. The observation uses the evaluator and the resolver of {lit}`runScriptStep`
with the optional initial database and catalog that they take; it has no copy of them.

* {lit}`Syntax.Statement.asQuery?` reads the query out of a {lit}`SELECT`.
* {lit}`resolveTwoState` resolves it against both catalogs.
* {lit}`observeTwoState` gives its output.
* {lit}`observeTwoState_ordinary` shows that a query with no source that has a schema name
  has the output of {lit}`runScriptStep`.
* {lit}`observeTwoState_initial_irrelevant` shows that a query that does not
  read the initial origin does not depend on the initial database. -/

/-- The output of a read-only query over the fixed initial database and the database of a connection,
with the values bound to its parameters, at the clock value of an index and with the counters of the
connection. A restriction of the resolver, and a query that the model does not describe, is
{name}`Output.unmodeled`. A table that the initial database lacks is SQLite's error {lit}`no such table: before.t`,
which is an {name}`Output.error`, as it is for a missing current table; it is never an empty result. The query
reads the initial database only through sources with a schema name, so a query with none does not read it. -/
def observeTwoState (context : ResolveContext) (clock : Option Clock) (index : Nat) (initial : Database)
    (connection : Connection) (parameters : List Value) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) : Output :=
  match resolveTwoState context initial.catalog connection.state.database.catalog query subqueries with
  | .error restriction => .unmodeled restriction.reason
  | .ok (resolved, _) =>
    resolvedStepOutput clock index connection parameters resolved (if usesSchema query subqueries then some initial else none)

/-- For every context, clock, index, initial database, connection, values and {lit}`SELECT` statement
such that neither its query nor a subquery has a source with a schema name, the observation is the output of the ordinary step of the statement
({name}`runScriptStep`). In plain words: the two-state observation extends the ordinary run
conservatively; without a source that has a schema name it gives the same output, including every restriction and every
failure, and it does not read the initial database. Proof sketch: {name}`runScriptStep_output` gives the output of the step
as the output of the resolved statement; the select case of {name}`resolveStatement` is
{name}`resolveSelect`, which is {name}`resolveTwoState` by {name}`resolveTwoState_ordinary`, and
the observation then passes {lit}`none` as the initial database, as the step does. -/
theorem observeTwoState_ordinary (context : ResolveContext) (clock : Option Clock) (index : Nat) (initial : Database)
    (connection : Connection) (parameters : List Value) (statement : Syntax.Statement)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery)
    (found : statement.asQuery? = some (query, subqueries)) (plain : usesSchema query subqueries = false) :
    observeTwoState context clock index initial connection parameters query subqueries =
      (runScriptStep context clock index connection statement parameters).output := by
  rw [Syntax.Statement.asQuery_eq] at found
  cases statement <;> simp only [ reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at found
  case select columns source joins filter groupBy orderBy limit offset subs having distinct compound =>
    obtain ⟨rfl, rfl⟩ := found
    rw [runScriptStep_output]
    simp only [observeTwoState, resolveTwoState_ordinary _ _ _ _ _ plain, resolveStatement_select, ResolveState.withCatalog_eq,
      Connection.resolveState, plain]
    cases resolveSelect context connection.state.database.catalog _ _ <;> rfl

/-- For every context, clock, index, two initial databases, connection, values, query and subqueries such that
neither the query nor a subquery has a source with a schema name, the observation is the same for both
initial databases. In plain words: a query with no source that names a schema is
independent of the initial database that is supplied, also of its catalog. Proof sketch: the resolution is
{name}`resolveSelect` for both ({name}`resolveTwoState_ordinary`) and the observation passes none. -/
theorem observeTwoState_unqualified_irrelevant (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (first second : Database) (connection : Connection) (parameters : List Value) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (plain : usesSchema query subqueries = false) :
    observeTwoState context clock index first connection parameters query subqueries =
      observeTwoState context clock index second connection parameters query subqueries := by
  simp [observeTwoState, resolveTwoState_ordinary _ _ _ _ _ plain, plain]

/-- For every context, clock, index, two initial databases with the same catalog, connection, values, query
and subqueries, if the resolution with the first one gives a resolved statement that has no source in the
initial database, then the observation is the same for both initial databases. In plain words: when the query
does not read the initial origin, for example because its only schema name is in a common table that the query
does not use, the rows of the initial database cannot change the output; the catalogs must agree, because the
catalog decides the resolution. Proof sketch: the resolution is the same for both catalogs, and
{name}`resolvedStepOutput_initial_irrelevant` shows that the output does not read the rows. -/
theorem observeTwoState_initial_irrelevant (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (first second : Database) (connection : Connection) (parameters : List Value) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (resolved : Resolved.Statement) (catalog : Catalog)
    (same : first.catalog = second.catalog)
    (found : resolveTwoState context first.catalog connection.state.database.catalog query subqueries =
      .ok (resolved, catalog))
    (plain : resolved.readsInitial = false) :
    observeTwoState context clock index first connection parameters query subqueries =
      observeTwoState context clock index second connection parameters query subqueries := by
  unfold observeTwoState
  rw [← same, found]
  dsimp only
  cases uses : usesSchema query subqueries
  · simp
  · simp only [ite_true]
    exact resolvedStepOutput_initial_irrelevant clock index connection parameters resolved (some first) (some second) plain

end Belay.Sqlite.Model
