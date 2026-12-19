module

import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.SettledRun
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.SettledRun
public import Belay.Sqlite.Model.Query.Calm.StatementClock
import all Belay.Sqlite.Model.Query.Calm.StatementClock
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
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

namespace Resolved

/-- Without a compound, every supplied subquery is nested.
Proof sketch: select the noncompound arm. -/
theorem Query.nestedSubqueries_simple (query : Query) (subs : List Query) (simple : query.compound = none) :
    query.nestedSubqueries subs = subs := by simp [Query.nestedSubqueries, simple]

/-- Source lookup determines whether the block readiness check can run.
Proof sketch: compute the source dispatch. -/
theorem Query.readiness_eq (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) :
    query.readiness context database initial = match query.source context database initial with
    | none => .refused
    | some source => query.readinessOn context source := by rfl

/-- Readiness on a source checks the actual run. Proof sketch: compute the run argument. -/
theorem Query.readinessOn_eq (context : EvalContext) (query : Query) (source : SourceRows) :
    query.readinessOn context source = query.readinessWith context source (query.run context source.rows) := by rfl

/-- A ready run has plain nested queries and passes the block checks.
Proof sketch: compute the conjunction over the optional run. -/
theorem Query.readyWith_eq (query : Query) (subs : List Query) (context : EvalContext)
    (ran : Option (SourceRows × QueryRun)) :
    query.readyWith subs context ran = (subqueriesPlain (query.nestedSubqueries subs) &&
      ran.all fun (source, run) => query.readinessWith context source run != .refused &&
        (query.coveredWith subs || !query.refusesDistinct context source.rows run)) := by rfl

/-- Nested dispatch decides support first and delegates to block readiness otherwise.
Proof sketch: compute the nested dispatch on the statement run. -/
theorem Query.described_eq (q : Query) (clock : Int) (counts : Counters) (params : List Value)
    (db : Database) (subs : List Query) (initial : Option Database) :
    q.described clock counts params db subs initial =
      let ctx := statementContext clock counts params db subs initial
      let ran := q.runOn clock counts params db subs initial
      match q.nestedAnswer subs ctx db initial ran with
      | some .refused => false
      | some .overflow | some .mismatch | some .function | some (.rows ..) => true
      | none => q.readyWith subs ctx ran := by rfl

/-- A simple source-free block with plain subqueries falls back to the block evaluator
when no reader returns an answer. Proof sketch: split on reader lookup and reduce
the structural dispatch using the empty source list. -/
theorem Query.nestedAnswer_sourceFree {q : Query} {subs : List Query} {ctx : EvalContext}
    {db : Database} {initial : Option Database} {ran : Option (SourceRows × QueryRun)}
    (empty : q.sources = []) (single : q.compound = none)
    (plain : subqueriesPlain (q.nestedSubqueries subs) = true)
    (reader : ∀ p, q.readerRoot? subs ctx = some p → p.answer ctx db initial ran = none) :
    q.nestedAnswer subs ctx db initial ran = none := by
  unfold Query.nestedAnswer
  split
  · exact reader _ ‹_›
  · simp [Query.structuralAnswer, Query.linkedAnswer, Query.usesBlock, Query.childIndices,
      empty, single, plain, guard, bind, Option.bind]
    rfl

end Resolved

/-- With no subqueries or aggregate cells there is no expression reader root.
Proof sketch: the first guard rejects an empty reading context. -/
theorem Resolved.Query.readerRoot_nil (query : Resolved.Query) (ctx : Resolved.EvalContext)
    (empty : ctx.aggregates = []) : query.readerRoot? [] ctx = none := by
  simp [Resolved.Query.readerRoot?, empty, guard]

/-- A DISTINCT refusal requires a fault-free run and unsettled output.
Proof sketch: compute the two checks. -/
theorem Resolved.Query.refusesDistinct_eq (context : Resolved.EvalContext) (query : Resolved.Query)
    (rows : List (List Value)) (run : Resolved.QueryRun) (readsOrder : Bool) :
    query.refusesDistinct context rows run readsOrder =
      (run.fault == .none && !query.distinctSettled context rows readsOrder) := by rfl

end Belay.Sqlite.Model
