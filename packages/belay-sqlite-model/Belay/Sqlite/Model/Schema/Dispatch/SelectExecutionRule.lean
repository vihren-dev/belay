import Belay.Sqlite.Model.Queries.Evaluation.PossibleResults
import Belay.Sqlite.Model.Schema.Dispatch.QueryOutputFacts
import Belay.Sqlite.Model.Queries.Evaluation.PlainQueryRules
import Belay.Sqlite.Model.Schema.Dispatch.PlainQueryRules
import Belay.Sqlite.Model.Queries.Steps.ReadinessLaws

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For each context, database, initial database, source and source rows {lit}`state` whose fault
is not {lean}`Resolved.Fault.must`: the source rows after the join of the source
({name}`Resolved.QuerySource.join`), if any, have a fault that is not {lean}`Resolved.Fault.must`.
Proof sketch: only a {lit}`json_each` source changes the fault, to the join with
{lean}`Resolved.Fault.may`. -/
theorem Resolved.QuerySource.join_fault_ne_must {context : Resolved.EvalContext}
    {database : Database} {initial : Option Database} {state result : Resolved.SourceRows}
    {join : Resolved.QuerySource} (clean : state.fault ≠ .must)
    (joined : join.join context database initial state = some result) : result.fault ≠ .must := by
  unfold Resolved.QuerySource.join at joined
  split at joined
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean
  · cases joined
    dsimp only
    split
    · cases fault : state.fault <;> simp_all [Resolved.Fault.join]
    · exact clean
  · dsimp only at joined
    split at joined
    · cases joined
    · cases joined
      exact clean
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean

/-- For each context, query, database and initial database: the source rows that
{name}`Resolved.Query.source` gives have a fault that is not {lean}`Resolved.Fault.must`.
Proof sketch: induction on the sources from the start, whose fault is
{lean}`Resolved.Fault.none`, with {name}`Resolved.QuerySource.join_fault_ne_must`. -/
theorem Resolved.Query.source_fault_ne_must {context : Resolved.EvalContext} {query :
  Resolved.Query}
    {database : Database} {initial : Option Database} {source : Resolved.SourceRows}
    (found : query.source context database initial = some source) : source.fault ≠ .must := by
  unfold Resolved.Query.source at found
  suffices folds : ∀ (sources : List Resolved.QuerySource) (state : Resolved.SourceRows),
      state.fault ≠ .must →
      sources.foldlM (Resolved.QuerySource.join context database initial) state = some source →
      source.fault ≠ .must from folds _ _ (by decide) found
  intro sources
  induction sources with
  | nil =>
    intro state clean done
    cases done
    exact clean
  | cons join rest ih =>
    intro state clean done
    simp only [List.foldlM_cons, bind, Option.bind] at done
    cases joined : join.join context database initial state with
    | none => rw [joined] at done; cases done
    | some next =>
      rw [joined] at done
      exact ih next (Resolved.QuerySource.join_fault_ne_must clean joined) done

/-- The readiness of a query statement on a connection at a clock value with the values bound to
its parameters ({name}`Connection.queryContextAt`), with its source rows {lit}`source` and its
bound query {lit}`bound`: each field is one condition under which the step outputs every result
that the model permits. -/
structure Connection.SelectReady (connection : Connection) (value : Int) (parameters : List Value)
    (query : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (bound : Resolved.Query) : Prop where
  /-- The block evaluator supplies the answer of the statement. -/
  dispatch : query.nestedAnswer subqueries (connection.queryContextAt value parameters query
    subqueries) connection.state.database none (query.runOn value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries) = none
  /-- Each counter that the statement reads has a known value. -/
  known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none
  /-- The query has the source rows {lit}`source` in the context of the statement. -/
  found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
    some source
  /-- No nested subquery has a fallible call ({name}`Resolved.subqueriesPlain`). -/
  plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  /-- The window binds to the query {lit}`bound` with the values ({name}`Resolved.Query.bindWindow`). -/
  window : query.bindWindow parameters = some bound
  /-- The readiness check of the query in the context of the statement
  ({name}`Resolved.Query.readiness`) gives {name}`Resolved.Readiness.noneFails`: no valid
  certificate fails. -/
  readiness : query.readiness (connection.queryContextAt value parameters query subqueries)
    connection.state.database = .noneFails
  /-- The meaning covers the statement ({name}`Resolved.Query.coveredWith`), or the records that
  {lit}`SELECT DISTINCT` keeps over the source rows do not depend on the plan
  ({name}`Resolved.Query.distinctSettled`). -/
  settled : (query.coveredWith subqueries ||
    query.distinctSettled (connection.queryContextAt value parameters query subqueries)
      source.rows) = true

/-- For each query statement that is ready ({name}`Connection.SelectReady`), with {lit}`run` the run
of the query over the source rows with the default certificate:
- the fault of the source rows is {lean}`Resolved.Fault.none`;
- the fault of the run is {lean}`Resolved.Fault.none`;
- the run does not overflow;
- the run is not a mismatch.
Proof sketch: {name}`Resolved.Query.readinessOn_noneFails` with the default certificate, which
arranges each group as it is. -/
theorem Connection.SelectReady.clean {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    source.fault = .none ∧
      (query.run (connection.queryContextAt value parameters query subqueries) source.rows).fault =
        .none ∧
      (query.run (connection.queryContextAt value parameters query subqueries)
        source.rows).overflow = false ∧
      (query.run (connection.queryContextAt value parameters query subqueries)
        source.rows).mismatch = false := by
  have answer := ready.readiness
  unfold Resolved.Query.readiness at answer
  rw [ready.found] at answer
  exact Resolved.Query.readinessOn_noneFails answer
    (Resolved.BlockCertificate.arrangesGroups_of_valid
      (Resolved.BlockCertificate.valid_default
        (connection.queryContextAt value parameters query subqueries) query source.rows))

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the source rows do not
possibly fail. -/
theorem Connection.SelectReady.sourceCertain {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    source.fault ≠ .may := by
  rw [ready.clean.1]
  decide

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the run has no window
mismatch. -/
theorem Connection.SelectReady.mismatch {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    (query.run (connection.queryContextAt value parameters query subqueries)
      source.rows).mismatch = false :=
  ready.clean.2.2.2

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the run has no
overflow. -/
theorem Connection.SelectReady.overflow {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    (query.run (connection.queryContextAt value parameters query subqueries)
      source.rows).overflow = false :=
  ready.clean.2.2.1

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the run has no fault,
neither certain nor possible. -/
theorem Connection.SelectReady.fault {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    (query.run (connection.queryContextAt value parameters query subqueries) source.rows).fault =
      .none :=
  ready.clean.2.1

end Belay.Sqlite.Model
