module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Claims.ScriptPermits
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import Belay.Sqlite.Model.Execution.StepRuleAttr
import all Belay.Sqlite.Model.Execution.Claims.PermittedQueryLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.ScriptPermits
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunAppendLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The exact step of a resolved query and the modeled choices in its output. -/

namespace Belay.Sqlite.Model

/-- For each resolved query, a missing clock or unknown counter ends its step with the
corresponding reason. A query outside the described fragment ends as unmodeled. A missing
source or result also ends the run. A window type mismatch, integer overflow and definite
function fault give their SQLite error codes, in that order. A permitted result
({name}`Resolved.Query.permittedOn`) gives {name}`Output.permitted`. Else, among the distinct,
sorted row results, no result ends the run, one gives rows, and two or more give a choice. A
continuing query keeps the connection and has no further execution. Proof sketch: the general output
equation and the read-only frame determine the whole step. Expand the output on query data. -/
@[step_rule] theorem runScriptStep_query_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {query : Resolved.Query} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement = .ok (.query query subqueries, after)) :
    runScriptStep context clock index connection statement parameters =
      let resolved := Resolved.Statement.query query subqueries
      let db := connection.state.database
      match statementClock clock index resolved with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown resolved.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let counters := connection.state.counters.view resolved.counterReads
          if query.described value counters parameters db subqueries then
            match query.outputOn value counters parameters db subqueries with
            | .unmodeled reason => .ended reason
            | out => .continued out connection []
          else .ended unmodeledHere := by
  let fromOutput : Output → RunStep
    | .unmodeled reason => .ended reason
    | out@(.rows _) | out@(.oneOf _) | out@(.done _) | out@(.error _) | out@(.permitted _) =>
      .continued out connection []
  have read : runScriptStep context clock index connection statement parameters =
      fromOutput (resolvedStepOutput clock index connection parameters (.query query subqueries)) := by
    have output := runScriptStep_output context clock index connection statement parameters
    simp only [found] at output
    cases step : runScriptStep context clock index connection statement parameters with
    | ended reason => rw [← output, step]; rfl
    | continued out next others =>
      obtain ⟨rfl, rfl⟩ := runScriptStep_readOnly_keeps found (.inl ⟨_, _, rfl⟩) step
      have ongoing := (runScriptStep_continued step).2
      rw [← output, step]
      cases out <;> first | rfl | cases ongoing
  rw [read]
  dsimp only
  cases clocked : statementClock clock index (.query query subqueries) with
  | none => simp [resolvedStepOutput, clocked, fromOutput]
  | some value =>
    cases known : connection.state.counters.firstUnknown
        (Resolved.Statement.query query subqueries).counterReads with
    | some kind => simp [resolvedStepOutput, clocked, known, fromOutput]
    | none =>
      rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked known]
      dsimp only
      split
      · cases query.outputOn value _ parameters connection.state.database subqueries <;> rfl
      · rfl

/-! The step of a query statement that the meaning covers and that the readiness check finds
ready (ADR 0035, D9): the step continues, and the results that it lets a program read are
exactly the canonical forms of the results of the meaning of the query, for a listed output and
for a permitted output alike. A proof about such a step reads the meaning and does not split on
the form of the output. -/

open Belay.Sqlite.Model.Bags

/-- {lit}`output.Shows result`: a program that reads the output reads the rows of the ranked
result {lit}`result`. In terms of the formula, the output is one of these:

* {lean}`Output.rows result`;
* {lean}`Output.permitted result`;
* {name}`Output.oneOf` of a list whose first result is {lit}`result`.

For example, {lean}`Output.rows []` shows the empty result. An error, {name}`Output.done` and
{name}`Output.unmodeled` show no result. An empty choice also shows no result. A postcondition can
inspect the chosen
output in the trace, so it can distinguish rows from a permitted output with the same sample. -/
def Output.Shows (output : Output) (result : Ranked (List Value)) : Prop :=
  output = .rows result ∨ output = .permitted result ∨ ∃ rest, output = .oneOf (result :: rest)

/-- For each output that shows a result ({name}`Output.Shows`): the output is no error
({name}`Output.isError` is false) and does not end the run ({name}`Output.endsRun` is false).
Proof sketch: by the three cases of the formula. -/
theorem Output.Shows.isError_endsRun {output : Output} {result : Ranked (List Value)}
    (shows : output.Shows result) : output.isError = false ∧ output.endsRun = false := by
  rcases shows with rfl | rfl | ⟨rest, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- For each list of results that is not empty, {name}`Output.ofResults` of the list:

* is {name}`Output.rows` of a result, or {name}`Output.oneOf` of a list with a first result;
* gives the rows of a result {lit}`x`, or a choice that contains {lit}`x`, exactly when
  {lit}`x` is the canonical form ({name}`Bags.Ranked.canon`) of a result of the list.

Proof sketch: {name}`Output.ofResults_listed` gives the listed results; an empty list of listed
results has no member, but the canonical form of each result of the list is a member. -/
theorem Output.ofResults_of_ne_nil {results : List (Ranked (List Value))} (filled : results ≠ []) :
    (∃ result, Output.ofResults results = .rows result ∨
        ∃ rest, Output.ofResults results = .oneOf (result :: rest)) ∧
      ∀ x, (Output.ofResults results = .rows x ∨
          ∃ choices, Output.ofResults results = .oneOf choices ∧ x ∈ choices) ↔
        ∃ result ∈ results, result.canon = x := by
  obtain ⟨listed, members, shown⟩ := Output.ofResults_listed results
  rw [shown]
  rcases listed with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil results filled
    exact absurd ((members result.canon).mpr ⟨result, member, rfl⟩) List.not_mem_nil
  · refine ⟨⟨first, Or.inl rfl⟩, fun x => ?_⟩
    rw [← members]
    simp [eq_comm]
  · refine ⟨⟨first, Or.inr ⟨second :: rest, rfl⟩⟩, fun x => ?_⟩
    rw [← members]
    simp

/-- The results of a ready query step (ADR 0035, D9): for each context, clock, index,
connection, statement and values, query with its subqueries, state after resolution and clock
value, if

* the statement resolves to the query on the connection, the clock of the statement at the index
  is the clock value ({name}`statementClock`), and the statement reads no unknown counter,
* the meaning covers the statement ({name}`Resolved.Query.coveredWith`),
* an empty subquery list implies that the root expressions contain no subquery, and
* the readiness check of the query in the context of the statement
  ({name}`Connection.queryContextAt`) gives {name}`Resolved.Readiness.noneFails`,

then the step ({name}`runScriptStep`) continues with an output and a connection, and:

* the output shows a result ({name}`Output.Shows`);
* a ranked result {lit}`result` is the rows of the output, a member of the choice of the output,
  or a result that the step permits ({name}`runScriptPermits`), exactly when the meaning of the
  query ({name}`Resolved.Query.meaning`) permits a result whose canonical form
  ({name}`Bags.Ranked.canon`) is {lit}`result`.

Proof sketch: {name}`Resolved.Query.outputOn_of_noneFails` gives the two forms of the output.
For a permitted output, {name}`runScriptPermits_query_iff` gives the results. For a listed
output, the meaning permits a result ({name}`Resolved.Query.meaning_of_noneFails`), so the list
is not empty, and {name}`Output.ofResults_of_ne_nil` gives the results. -/
theorem runScriptStep_query_meaning {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {after : ResolveState} {value : Int}
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (.query query subqueries, after))
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (known : connection.state.counters.firstUnknown
      (Resolved.Statement.query query subqueries).counterReads = none)
    (linked : subqueries = [] → query.withoutExpressionSubqueries = true)
    (covered : query.coveredWith subqueries = true)
    (ready : query.readiness (connection.queryContextAt value parameters query subqueries)
      connection.state.database = .noneFails) :
    ∃ output next others,
      runScriptStep context clock index connection statement parameters =
          .continued output next others ∧
        (∃ result, output.Shows result) ∧
        ∀ result, ((output = .rows result ∨ ∃ choices, output = .oneOf choices ∧ result ∈ choices) ∨
            runScriptPermits context clock index connection statement parameters result) ↔
          ∃ meant, query.meaning (connection.queryContextAt value parameters query subqueries)
            connection.state.database none subqueries meant ∧ meant.canon = result := by
  have shown := runScriptStep_output_of_resolved (clock := clock) (index := index)
    (parameters := parameters) resolved
  rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked
    known] at shown
  obtain ⟨described, forms⟩ := Resolved.Query.outputOn_of_noneFails linked covered ready
  simp only [described, ↓reduceIte] at shown
  generalize step : runScriptStep context clock index connection statement parameters = ran
    at shown
  have continues : ∀ output, ran.output = output → (∀ reason, output ≠ .unmodeled reason) →
      ∃ next others, ran = .continued output next others := by
    intro output equal modeled
    cases ran with
    | ended reason => exact absurd equal.symm (modeled reason)
    | continued out next others => exact ⟨next, others, by simp_all [RunStep.output]⟩
  rcases forms with ⟨sample, _, out⟩ | ⟨results, out, admits⟩
  · rw [out] at shown
    obtain ⟨next, others, rfl⟩ := continues _ shown (fun _ => by simp)
    refine ⟨.permitted sample, next, others, rfl, ⟨sample, Or.inr (Or.inl rfl)⟩,
      fun result => ?_⟩
    simp only [reduceCtorEq, false_and, exists_false, or_self, false_or]
    exact runScriptPermits_query_iff (by rw [step]; rfl) resolved clocked result
  · rw [out] at shown
    have coveredParts := covered
    simp only [Resolved.Query.coveredWith_eq, Bool.and_eq_true, Option.isNone_iff_eq_none]
      at coveredParts
    obtain ⟨⟨empty, simple⟩, plain⟩ := coveredParts
    have clean : (query :: subqueries).all Resolved.Query.withoutExpressionSubqueries = true := by
      cases List.isEmpty_iff.mp empty
      simp [linked rfl]
    have filled : results ≠ [] := by
      obtain ⟨_, _, meaning⟩ := Resolved.Query.meaning_of_noneFails simple plain clean ready
        (by
          cases List.isEmpty_iff.mp empty
          exact Resolved.Query.readerRoot_nil _ _ (Resolved.statementContext_aggregates _ _ _ _ _ _))
      obtain ⟨listed, member, _⟩ := (admits _).mpr
        ⟨_, meaning, rfl⟩
      exact List.ne_nil_of_mem member
    obtain ⟨⟨first, shape⟩, listedIff⟩ := Output.ofResults_of_ne_nil filled
    obtain ⟨next, others, rfl⟩ := continues _ shown (fun reason => by
      rcases shape with equal | ⟨rest, equal⟩ <;> rw [equal] <;> simp)
    have notPermitted : (runScriptStep context clock index connection statement
        parameters).output.isPermitted = false := by
      rw [step]
      rcases shape with equal | ⟨rest, equal⟩ <;> simp [RunStep.output, equal, Output.isPermitted]
    refine ⟨_, next, others, rfl, ⟨first, ?_⟩, fun result => ?_⟩
    · rcases shape with equal | ⟨rest, equal⟩
      · exact Or.inl equal
      · exact Or.inr (Or.inr ⟨rest, equal⟩)
    · rw [or_iff_left (runScriptPermits_of_not_permitted notPermitted result), listedIff result,
        admits result]

end Belay.Sqlite.Model
