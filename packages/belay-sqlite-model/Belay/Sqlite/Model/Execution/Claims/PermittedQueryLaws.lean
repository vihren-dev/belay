module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import Belay.Sqlite.Model.Query.Steps.NestedCheckLaws
import Belay.Sqlite.Model.Query.Steps.PermittedLaws -- shake: keep (Verso reference to permittedOn_of_plain)
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.ScriptPermits
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The sample of an output {lit}`Output.permitted` satisfies the predicate of the permitted
results of its step ({lit}`runScriptPermits`, ADR 0035, D9 (p2)): the sample is the canonical form
of a result that the meaning of the query permits. -/

namespace Belay.Sqlite.Model

/-- For each list of ranked results: {name}`Output.ofResults` of the list is not
{name}`Output.permitted`. Proof sketch: each case of the definition gives another constructor. -/
theorem Output.ofResults_isPermitted (results : List (Bags.Ranked (List Value))) :
    (Output.ofResults results).isPermitted = false := by
  unfold Output.ofResults
  split <;> rfl

/-- For each clock value, values, query with its subqueries, state, run, transition and initial
database: if {name}`Resolved.Query.permittedOn` gives no sample for the query on the state, the
output of the statement ({name}`Output.ofStep`) is not {name}`Output.permitted`. Proof sketch:
an error is no permitted result; else the query gives {name}`Output.ofResults` of its possible
results ({name}`Output.ofResults_isPermitted`) or an unmodeled output. -/
theorem Output.ofStep_query_isPermitted {value : Int} {parameters : List Value}
    {query : Resolved.Query} {subqueries : List Resolved.Query} {state : SqlState}
    {run : StatementRun} {transition : SqlTransition} {initial : Option Database}
    (listed : query.permittedOn value
      (state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      state.database subqueries initial = none) :
    (Output.ofStep value parameters (.query query subqueries) state run transition
      initial).isPermitted = false := by
  unfold Output.ofStep
  split <;> try rfl
  dsimp only
  rw [listed]
  dsimp only
  split
  · exact Output.ofResults_isPermitted _
  · rfl

/-- For each clock, index, connection, values, query with its subqueries and initial database:
if {name}`Resolved.Query.permittedOn` gives no sample for the query on the connection at each
clock value, the output of the statement ({name}`resolvedStepOutput`) is not
{name}`Output.permitted`. For example, a query that is not an aggregate query and has no
DISTINCT gives no sample ({name}`Resolved.Query.permittedOn_of_plain`). Proof sketch: an
unmodeled output is no permitted result; else {name}`Output.ofStep_query_isPermitted`. -/
theorem resolvedStepOutput_query_isPermitted {clock : Option Clock} {index : Nat}
    {connection : Connection} {parameters : List Value} {query : Resolved.Query}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listed : ∀ value, query.permittedOn value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries initial = none) :
    (resolvedStepOutput clock index connection parameters (.query query subqueries)
      initial).isPermitted = false := by
  unfold resolvedStepOutput
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · exact Output.ofStep_query_isPermitted (listed _)

/-- For each clock value, values, resolved statement, state, run, transition, initial database and
ranked result {lit}`sample`: when the statement has linked expressions and the output of the statement ({name}`Output.ofStep`) is
{lean}`Output.permitted sample`, the meaning of the statement permits {lit}`sample`
({name}`Resolved.Statement.MeaningPermits`) with the counters and the database of the state.
Proof sketch: only a query that {name}`Resolved.Query.permittedOn` covers gives the output
{name}`Output.permitted`, and {name}`Resolved.Query.permittedOn_sound` gives the result. -/
theorem Output.ofStep_permitted {value : Int} {parameters : List Value}
    {resolved : Resolved.Statement} {state : SqlState} {run : StatementRun}
    {transition : SqlTransition} {initial : Option Database} {sample : Bags.Ranked (List Value)}
    (linked : resolved.ExpressionsLinked)
    (permitted : Output.ofStep value parameters resolved state run transition initial =
      .permitted sample) :
    resolved.MeaningPermits value state.counters parameters state.database sample initial := by
  unfold Output.ofStep at permitted
  split at permitted
  · cases permitted
  all_goals first
    | cases permitted
    | skip
  split at permitted
  · split at permitted
    · rename_i found
      cases permitted
      exact Resolved.Query.permittedOn_sound linked found
    · split at permitted
      · have shape := congrArg Output.isPermitted permitted
        rw [Output.ofResults_isPermitted] at shape
        cases shape
      · cases permitted
  all_goals
    split at permitted
    · split at permitted <;> cases permitted
    · cases permitted

/-- The sample of an output {name}`Output.permitted` is permitted (ADR 0035, D9 (p2)): for each
context, clock, index, connection, statement, values and ranked result {lit}`sample`, if query resolution with an empty list gives an
expression-free root and the output
of the step ({name}`runScriptStep`) is {lean}`Output.permitted sample`, the step permits
{lit}`sample` ({name}`runScriptPermits`).
Proof sketch: the output of the step is the output of the resolved statement
({name}`runScriptStep_output`); follow the steps of {name}`runScriptStepWith` to the run, whose
output gives the meaning ({name}`Output.ofStep_permitted`). -/
theorem runScriptPermits_of_output {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {sample : Bags.Ranked (List Value)}
    (linked : ∀ q subs after, resolveStatement context connection.resolveState statement =
      .ok (.query q subs, after) → subs = [] → q.withoutExpressionSubqueries = true)
    (output : (runScriptStep context clock index connection statement parameters).output =
      .permitted sample) :
    runScriptPermits context clock index connection statement parameters sample := by
  have shown := runScriptStep_output context clock index connection statement parameters
  rw [output] at shown
  unfold runScriptPermits
  obtain ⟨next, others, step⟩ : ∃ next others,
      runScriptStep context clock index connection statement parameters =
        .continued (.permitted sample) next others := by
    cases found : runScriptStep context clock index connection statement parameters with
    | ended _ => rw [found] at output; cases output
    | continued out next others =>
      rw [found] at output
      cases output
      exact ⟨next, others, rfl⟩
  rw [step]
  unfold runScriptStepWith
  cases found : resolveStatement context connection.resolveState statement with
  | error _ => rw [found] at shown; cases shown
  | ok pair =>
    obtain ⟨resolved, after⟩ := pair
    rw [found] at shown
    simp only at shown ⊢
    unfold resolvedStepOutput at shown
    cases clocked : statementClock clock index resolved with
    | none => rw [clocked] at shown; cases shown
    | some value =>
      rw [clocked] at shown
      simp only at shown ⊢
      cases known : connection.state.counters.firstUnknown resolved.counterReads with
      | some _ => rw [known] at shown; cases shown
      | none =>
        rw [known] at shown
        simp only at shown ⊢
        split
        · rename_i notReady
          simp only [notReady, ↓reduceIte] at shown
          cases shown
        · rename_i ready
          simp only [ready] at shown
          apply Output.ofStep_permitted _ shown.symm
          cases resolved <;> try trivial
          exact linked _ _ _ found

/-! The results that a step with the output {lit}`Output.permitted` permits
({lit}`runScriptPermits`, ADR 0035 D9 (p2)) are the results that the meaning of its resolved
statement permits. For a query, these are the canonical forms of the results that the meaning of
the query permits ({lit}`Resolved.Query.meaning`). A proof about such a step thus continues with
goals over the meaning. -/

/-- For each context, clock, index, connection, statement, values, resolved statement, state
after resolution, clock value and ranked result {lit}`result`: if

* the output of the step ({name}`runScriptStep`) is a permitted result
  ({name}`Output.isPermitted`),
* the statement resolves to the resolved statement on the connection, and
* the clock of the resolved statement at the index is the clock value ({name}`statementClock`),

then the step permits {lit}`result` ({name}`runScriptPermits`) exactly when the meaning of the
resolved statement permits it at the clock value, with the counters and the database of the
connection ({name}`Resolved.Statement.MeaningPermits`). Proof sketch: the output of the step is
the output of the resolved statement ({name}`runScriptStep_output`); a permitted output shows
that each counter that the statement reads is known and that the run is ready, so
{name}`runScriptStepWith` reaches the meaning. -/
theorem runScriptPermits_iff_meaningPermits {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {resolvedStatement : Resolved.Statement} {after : ResolveState}
    {value : Int}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (resolvedStatement, after))
    (clocked : statementClock clock index resolvedStatement = some value)
    (result : Bags.Ranked (List Value)) :
    runScriptPermits context clock index connection statement parameters result ↔
      resolvedStatement.MeaningPermits value connection.state.counters parameters
        connection.state.database result := by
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
  cases known : connection.state.counters.firstUnknown resolvedStatement.counterReads with
  | some _ => rw [known] at shown; cases shown
  | none =>
    rw [known] at shown
    simp only at shown ⊢
    split
    · rename_i notReady
      simp only [notReady, ↓reduceIte] at shown
      cases shown
    · exact Iff.rfl

/-- For each context, clock, index, connection, statement, values, query with its subqueries,
state after resolution, clock value and ranked result {lit}`result`: if the output of the step
is a permitted result ({name}`Output.isPermitted`), the statement resolves to the query, and the
clock of the statement at the index is the clock value ({name}`statementClock`), then the step
permits {lit}`result` ({name}`runScriptPermits`) exactly when the meaning of the query
({name}`Resolved.Query.meaning`) in the context of the statement
({name}`Resolved.statementContext`, with the counters that the statement reads) on the database
of the connection permits a ranked result whose canonical form ({name}`Bags.Ranked.canon`) is
{lit}`result`. Proof sketch: {name}`runScriptPermits_iff_meaningPermits` and the query case of
{name}`Resolved.Statement.MeaningPermits`. -/
theorem runScriptPermits_query_iff {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {after : ResolveState} {value : Int}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (.query query subqueries, after))
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (result : Bags.Ranked (List Value)) :
    runScriptPermits context clock index connection statement parameters result ↔
      ∃ meant, query.meaning (Resolved.statementContext value
          (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries none)
        connection.state.database none subqueries meant ∧ meant.canon = result :=
  runScriptPermits_iff_meaningPermits permitted resolved clocked result

/-! The Level 1 check (ADR 0035, D7) proves results that a step with the output
{lit}`Output.permitted` permits ({lit}`runScriptPermits`, D9 (p2)): a certificate that passes the
check of a result in the context of the statement shows that the meaning of the query permits it,
also when the result is not the sample of the output. -/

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
