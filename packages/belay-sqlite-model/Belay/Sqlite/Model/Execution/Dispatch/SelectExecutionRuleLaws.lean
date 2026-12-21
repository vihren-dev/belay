module

public import Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Readiness conditions ensuring a query statement produces its modeled results. -/

namespace Belay.Sqlite.Model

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
  rw [Resolved.Query.readiness_of_source ready.found] at answer
  exact Resolved.Query.readinessOn_noneFails answer
    (Resolved.BlockCertificate.arrangesGroups_of_valid
      (Resolved.BlockCertificate.valid_default
        (connection.queryContextAt value parameters query subqueries) query source.rows))

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the run has no window
mismatch. Proof sketch: project the mismatch field from {name}`Connection.SelectReady.clean`. -/
theorem Connection.SelectReady.mismatch {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    (query.run (connection.queryContextAt value parameters query subqueries)
      source.rows).mismatch = false :=
  ready.clean.2.2.2

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the run has no
overflow. Proof sketch: project the overflow field from {name}`Connection.SelectReady.clean`. -/
theorem Connection.SelectReady.overflow {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    (query.run (connection.queryContextAt value parameters query subqueries)
      source.rows).overflow = false :=
  ready.clean.2.2.1

/-- For each query statement that is ready ({name}`Connection.SelectReady`): the run has no fault,
neither certain nor possible. Proof sketch: project the fault field from {name}`Connection.SelectReady.clean`. -/
theorem Connection.SelectReady.fault {connection : Connection} {value : Int}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (ready : connection.SelectReady value parameters query subqueries source bound) :
    (query.run (connection.queryContextAt value parameters query subqueries) source.rows).fault =
      .none :=
  ready.clean.2.1

end Belay.Sqlite.Model
