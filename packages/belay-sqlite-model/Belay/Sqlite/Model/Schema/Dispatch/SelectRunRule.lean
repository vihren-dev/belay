import Belay.Sqlite.Model.Query.Eval.SourceFaultLaws
import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import Belay.Sqlite.Model.Query.Eval.SettledRunLaws
import Belay.Sqlite.Model.Schema.Dispatch.SelectExecutionRule
import Belay.Sqlite.Model.Query.Eval.SelectRunRuleLaws

set_option doc.verso true

/-! The run rule of a SELECT (ADR 0027, D5): the run of a query that is no compound, with its
window bound, splits into the obligations of its phases. It has no window mismatch; it overflows
exactly when an aggregate fails ({lit}`Query.fails`); and it has no fault exactly when no
expression certainly or possibly fails ({lit}`Query.mustFail`, {lit}`Query.mayFail`). A statement
that the meaning does not cover also needs {lit}`SELECT DISTINCT` to keep the same records in every
order ({lit}`Query.distinctRecordsCertain`). -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, values, database, subqueries and optional initial database,
the values of the parameters of the statement's context ({name}`Resolved.statementContext`) are
the given values. Proof sketch: every depth of {name}`Resolved.subqueryContext` keeps them. -/
@[simp] theorem Resolved.statementContext_parameters (clock : Int) (counters : Counters) (parameters : List Value)
    (database : Database) (subqueries : List Resolved.Query) (initial : Option Database) :
    (Resolved.statementContext clock counters parameters database subqueries initial).parameters = parameters := by
  unfold Resolved.statementContext
  generalize subqueries.length = depth
  cases depth <;> rfl

/-- For every connection, clock value, values, query that is no compound, subqueries, source
rows and query {lit}`bound` that the window binds to with the values: the query is ready
({name}`Connection.SelectReady`) when each counter that it reads is known, it has the source rows,
no nested subquery has a fallible call, the source does not possibly fail, and {lit}`bound` over
the source rows overflows in no valid arrangement of its calls
({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`) and does not certainly or possibly
fail, and the meaning covers the statement ({name}`Resolved.Query.coveredWith`) or {lit}`bound`
keeps the same whole records, with their sort values, for {lit}`DISTINCT` in every order
({name}`Resolved.Query.distinctRecordsCertain`). For a query that is not an aggregate query, the
overflow premise holds by {lit}`rfl`. Assume block dispatch.
Proof sketch: {name}`Resolved.Query.run_clean_iff` in
the context of the statement, whose values are the given ones
({name}`Resolved.statementContext_parameters`), gives the run of the default certificate; the
readiness check then gives {name}`Resolved.Readiness.noneFails`. -/
theorem Connection.SelectReady.of_phases {connection : Connection} {value : Int} {parameters : List Value}
    {query : Resolved.Query} {subqueries : List Resolved.Query} {source : Resolved.SourceRows} {bound : Resolved.Query}
    (single : query.compound = none)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (noOverflow : bound.overflowOutcome (connection.queryContextAt value parameters query
      subqueries)
      source.rows = some false)
    (noMustFail : bound.mustFail (connection.queryContextAt value parameters query subqueries) source.rows = false)
    (noMayFail : bound.mayFail (connection.queryContextAt value parameters query subqueries) source.rows = false)
    (settled : (query.coveredWith subqueries || bound.distinctRecordsCertain
      (connection.queryContextAt value parameters query subqueries) source.rows) = true)
    (dispatch : query.nestedAnswer subqueries
      (connection.queryContextAt value parameters query subqueries) connection.state.database none
      (query.runOn value (connection.state.counters.view
        (Resolved.Statement.query query subqueries).counterReads) parameters
          connection.state.database
        subqueries) = none := by rfl) :
    connection.SelectReady value parameters query subqueries source bound := by
  have bound' : query.bindWindow (connection.queryContextAt value parameters query
    subqueries).parameters = some bound := by simpa using window
  have clean := (Resolved.Query.run_clean_iff (connection.queryContextAt value parameters query
    subqueries) query source.rows single bound').mpr
    ⟨Resolved.Query.fails_of_overflowOutcome noOverflow
      (Resolved.BlockCertificate.arrangesGroups_of_valid
        (Resolved.BlockCertificate.valid_default (connection.queryContextAt value parameters query
          subqueries) bound source.rows)),
      noMustFail, noMayFail⟩
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  have overflowOn : query.overflowOn (connection.queryContextAt value parameters query subqueries)
      source.rows = some false := by
    unfold Resolved.Query.overflowOn
    rw [single, bound']
    exact noOverflow
  refine ⟨dispatch, known, found, plain, window, ?_, ?_⟩
  unfold Resolved.Query.readiness
  rw [found]
  unfold Resolved.Query.readinessOn Resolved.Query.readinessWith
  · simp [sourceNone, clean.1, clean.2.2, overflowOn]
  · rw [Resolved.Query.distinctSettled_single source.rows single bound']
    exact settled

end Belay.Sqlite.Model
