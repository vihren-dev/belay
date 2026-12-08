import Belay.Sqlite.Model.Programs.Scripts.PermittedSample
import Belay.Sqlite.Model.Queries.Steps.BlockCheckIn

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
* the query is not compound and has no derived source, and
* the certificate passes the Level 1 check of {lit}`result` ({name}`Resolved.Query.check`) in the
  context of the statement ({name}`Resolved.statementContext`) on the database of the connection,

then the step permits the canonical form of {lit}`result`. Proof sketch: the output of the step
is the output of the resolved statement ({name}`runScriptStep_output`), so each counter that the
statement reads is known and the run is ready; the predicate is then the meaning of the query,
and {name}`Resolved.Query.check_sound` gives the result. -/
theorem runScriptPermits_of_check {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {after : ResolveState} {value : Int} {certificate : Resolved.BlockCertificate}
    {result : Bags.Ranked (List Value)}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (.query query subqueries, after))
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (simple : query.compound = none) (plain : query.sources.all (!·.source.isSubquery) = true)
    (check : query.check (Resolved.statementContext value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries) connection.state.database none certificate
      result = true) :
    runScriptPermits context clock index connection statement parameters result.canon := by
  obtain ⟨next, others, sample, step⟩ : ∃ next others sample,
      runScriptStep context clock index connection statement parameters =
        .continued (.permitted sample) next others := by
    revert permitted
    cases runScriptStep context clock index connection statement parameters with
    | ended _ => simp [RunStep.output, Output.isPermitted]
    | continued out next others =>
      cases out <;> simp [RunStep.output, Output.isPermitted]
  have shown := runScriptStep_output context clock index connection statement parameters
  rw [step, resolved] at shown
  unfold runScriptPermits
  rw [step]
  unfold runScriptStepWith
  rw [resolved]
  simp only [RunStep.output] at shown ⊢
  unfold resolvedStepOutput at shown
  rw [clocked] at shown ⊢
  simp only at shown ⊢
  cases known : connection.state.counters.firstUnknown
      (Resolved.Statement.query query subqueries).counterReads with
  | some _ => rw [known] at shown; cases shown
  | none =>
    rw [known] at shown
    simp only at shown ⊢
    split
    · rename_i notReady
      simp only [notReady, ↓reduceIte] at shown
      cases shown
    · exact Resolved.Query.check_sound simple plain check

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
