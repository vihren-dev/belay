module

public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.PossibleOn
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Resolution.Exec

public section

set_option doc.verso true

/-! Agreement on query results when an unread database changes. -/

namespace Belay.Sqlite.Model

/-- For every query, clock value, counters, values, database, subqueries and two optional initial
databases, a query and subqueries with no source in the initial database run the same whichever
initial database is given ({name}`Resolved.Query.runOn`). Proof sketch: apply {name}`Resolved.Query.runOn_agrees`
with the initial-origin agreement adapter. -/
theorem Resolved.Query.runOn_initial_irrelevant (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query) (first second : Option Database)
    (own : query.readsInitial = false) (nested : ∀ other ∈ subqueries, other.readsInitial = false) :
    query.runOn clock counters parameters database subqueries first =
      query.runOn clock counters parameters database subqueries second :=
  Resolved.Query.runOn_agrees query clock counters parameters database database subqueries first second
    (Resolved.Query.Agrees.of_noInitial database first second query own)
    (fun other member => Resolved.Query.Agrees.of_noInitial database first second other (nested other member))

/-- As {name}`Resolved.Query.runOn_initial_irrelevant`, for the results that SQLite may give
({name}`Resolved.Query.possibleOn`). Proof sketch: apply
{name}`Resolved.Query.possibleOn_agrees` with the initial-origin agreement adapter. -/
theorem Resolved.Query.possibleOn_initial_irrelevant (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query) (first second : Option Database)
    (own : query.readsInitial = false) (nested : ∀ other ∈ subqueries, other.readsInitial = false) :
    query.possibleOn clock counters parameters database subqueries first =
      query.possibleOn clock counters parameters database subqueries second :=
  Resolved.Query.possibleOn_agrees query clock counters parameters database database subqueries first second
    (Resolved.Query.Agrees.of_noInitial database first second query own)
    (fun other member => Resolved.Query.Agrees.of_noInitial database first second other (nested other member))

/-- For every query, clock value, counters, values, two databases, subqueries and optional initial database,
a query and subqueries with no current table and no pragma source give the same results that SQLite may
give whichever current database is given. In plain words: the rows of {lit}`before.t` do not
change when the current database changes. Proof sketch: apply
{name}`Resolved.Query.possibleOn_agrees` with the current-origin agreement adapter. -/
theorem Resolved.Query.possibleOn_current_irrelevant (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (first second : Database) (subqueries : List Resolved.Query) (initial : Option Database)
    (own : query.readsCurrent = false) (nested : ∀ other ∈ subqueries, other.readsCurrent = false) :
    query.possibleOn clock counters parameters first subqueries initial =
      query.possibleOn clock counters parameters second subqueries initial :=
  Resolved.Query.possibleOn_agrees query clock counters parameters first second subqueries initial initial
    (Resolved.Query.Agrees.of_noCurrent first second initial query own)
    (fun other member => Resolved.Query.Agrees.of_noCurrent first second initial other (nested other member))

/-- Query support is independent of an initial database that no source reads.
Proof sketch: the execution, context and answer of every nested query agree. -/
theorem Resolved.Query.described_initial_irrelevant (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query) (first second : Option Database)
    (own : query.readsInitial = false) (nested : ∀ other ∈ subqueries, other.readsInitial = false) :
    query.described clock counters parameters database subqueries first =
      query.described clock counters parameters database subqueries second := by
  simp only [Resolved.Query.described, query.runOn_initial_irrelevant clock counters parameters database
    subqueries first second own nested, Resolved.statementContext_agrees clock counters parameters
      database database subqueries first second fun other member =>
        Resolved.Query.Agrees.of_noInitial database first second other (nested other member),
    query.nestedAnswer_agrees subqueries _
      (Resolved.Query.Agrees.of_noInitial database first second query own)
      (fun other h => Resolved.Query.Agrees.of_noInitial database first second other (nested other h))]

end Belay.Sqlite.Model
