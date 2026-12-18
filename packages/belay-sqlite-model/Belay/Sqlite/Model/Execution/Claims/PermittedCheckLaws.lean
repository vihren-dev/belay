module

public import Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionRootSoundLaws
import Belay.Sqlite.Model.Query.Steps.NestedCheckLaws
import all Belay.Sqlite.Model.Execution.Claims.PermittedMeaningLaws
import all Belay.Sqlite.Model.Execution.Claims.PermittedSampleLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.ScriptPermits
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The Level 1 check (ADR 0035, D7) proves results that a step with the output
{lit}`Output.permitted` permits ({lit}`runScriptPermits`, D9 (p2)): a certificate that passes the
check of a result in the context of the statement shows that the meaning of the query permits it,
also when the result is not the sample of the output. -/

namespace Belay.Sqlite.Model

/-- For each context, clock, index, connection, statement, values, query with its subqueries,
state after resolution, clock value, certificate and ranked result {lit}`result`: if

* the output of the step ({name}`runScriptStep`) is a permitted result
  ({name}`Output.isPermitted`),
* the statement resolves to the query on the connection, and the clock of the statement at the
  index is the clock value ({name}`statementClock`),
* dispatch selects structural meaning and the linked root uses this query list, and
* the certificate passes the Level 1 check of {lit}`result` ({name}`Resolved.LinkedRoot.check`) in the
  context of the statement ({name}`Resolved.statementContext`) on the database of the connection,

then the step permits the canonical form of {lit}`result`. Proof sketch: the output of the step
is the output of the resolved statement ({name}`runScriptStep_output`), so each counter that the
statement reads is known and the run is ready; the predicate is then the meaning of the query,
and {name}`Resolved.LinkedRoot.check_sound` gives the result. -/
theorem runScriptPermits_of_check {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {after : ResolveState} {value : Int} (root : Resolved.LinkedRoot query)
    {certificate : root.tree.Cert}
    {result : Bags.Ranked (List Value)}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (.query query subqueries, after))
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (links : root.subs = subqueries)
    (check : root.check (Resolved.statementContext value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries) connection.state.database none certificate
      result = true)
    (structural : query.readerRoot? subqueries (Resolved.statementContext value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries) = none := by rfl) :
    runScriptPermits context clock index connection statement parameters result.canon := by
  apply (runScriptPermits_query_iff permitted resolved clocked _).mpr
  obtain ⟨rank, allowed, same⟩ := root.check_sound _ _ _ _ _ check
  refine ⟨rank, ?_, same⟩
  rw [Resolved.Query.meaning_eq, structural]
  exact ⟨root, links, allowed⟩

/-- For a permitted step that resolves to a query at the supplied clock value, assume
the statement context selects the expression root. If all reads of the certificate succeed
and its Level 1 check accepts a ranking, the step permits the canonical ranking.
Apply {name}`Resolved.ExpressionRoot.check_sound` in the selected public meaning. -/
theorem runScriptPermits_of_expressionCheck {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {query : Resolved.Query} {subs : List Resolved.Query}
    {after : ResolveState} {value : Int} (root : Resolved.ExpressionRoot query)
    {certificate : root.Cert} {result : Bags.Ranked (List Value)}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (.query query subs, after))
    (clocked : statementClock clock index (.query query subs) = some value)
    (ctx : Resolved.EvalContext)
    (contextEq : Resolved.statementContext value
      (connection.state.counters.view (Resolved.Statement.query query subs).counterReads)
      parameters connection.state.database subs = ctx)
    (selected : query.readerRoot? subs ctx = some root)
    (safe : root.ReadsSucceed ctx connection.state.database none certificate.2)
    (checked : root.check ctx connection.state.database none certificate result = true) :
    runScriptPermits context clock index connection statement parameters result.canon := by
  apply (runScriptPermits_query_iff permitted resolved clocked _).mpr
  rw [contextEq]
  simp only [Resolved.Query.meaning_eq, selected]
  exact root.check_sound _ _ _ _ _ checked safe

/-- For each context, clock, index, connection, statement, values and ranked result: if the
output of the step is not a permitted result ({name}`Output.isPermitted` is false), the step
permits no result besides its output ({name}`runScriptPermits` is false). Proof sketch: each
branch of {name}`runScriptPermits` for such an output is {lean}`False`. -/
theorem not_runScriptPermits_of_listed {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {result : Bags.Ranked (List Value)}
    (listed : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = false) :
    ¬ runScriptPermits context clock index connection statement parameters result := by
  unfold runScriptPermits
  revert listed
  cases runScriptStep context clock index connection statement parameters with
  | ended _ => simp
  | continued out next others =>
    cases out <;> simp [RunStep.output, Output.isPermitted]

end Belay.Sqlite.Model
