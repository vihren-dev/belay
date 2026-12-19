module

import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.CompoundRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Calm.ExecutionError
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.SumCertain
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
public import Belay.Sqlite.Model.Query.Calm.ExecutionError
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Calm.SumCertain
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun

public section

set_option doc.verso true

/-! Readiness proofs use these laws to rule out failure cases. A single query block
without aggregation cannot have aggregate overflow. When the readiness check does
not refuse, the source is faultless and the run cannot have a possible fault
({lit}`Fault.may`). These facts let callers reason about the remaining outcomes
without repeating the window and fault checks. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each context, query that is not compound and not an aggregate query, and source rows: the
overflow of the query ({name}`Query.overflowOn`) is {lean}`some false`. Proof sketch: the bound
query keeps the aggregate flag ({name}`Query.bindWindow_some`). -/
theorem Query.overflowOn_of_not_aggregate {context : EvalContext} {query : Query}
    (single : query.compound = none) (aggregate : query.aggregate = false)
    (rows : List (List Value)) : query.overflowOn context rows = some false := by
  unfold Query.overflowOn
  rw [single]
  cases window : query.bindWindow context.parameters with
  | none => rfl
  | some bound =>
    obtain ⟨_, _, shape⟩ := Query.bindWindow_some context.parameters query bound window
    subst shape
    simp [Query.overflowOutcome, aggregate]

/-- For each context, query, source rows and run on which the readiness check
({name}`Query.readinessWith`) does not refuse: the source rows have the fault
{lean}`Fault.none`, and the fault of the run is not {lean}`Fault.may`. Proof sketch: the first
branch of {name}`Query.readinessWith` refuses when the source has a fault or the run has the fault
{lean}`Fault.may`; an answer that is not {lit}`refused` rules out that branch, which gives both
facts. -/
theorem Query.readinessWith_ne_refused {context : EvalContext} {query : Query}
    {source : SourceRows} {run : QueryRun} (ready : query.readinessWith context source run ≠
      .refused) :
    source.fault = .none ∧ run.fault ≠ .may := by
  unfold Query.readinessWith at ready
  by_cases refused : (source.fault != .none || run.fault == .may) = true
  · simp only [refused, ↓reduceIte, ne_eq, not_true_eq_false] at ready
  · simpa using refused

/-- A mismatch takes priority over overflow and a required function fault.
Proof sketch: expand the ordered tests in the error selector. -/
theorem QueryRun.error_eq (run : QueryRun) :
    run.error = (if run.mismatch then some .datatypeMismatch
      else if run.overflow then some .integerOverflow
      else if run.fault == .must then some .functionError else none) := by rfl

/-- A successful lookup reduces readiness to the check on the source rows.
Proof sketch: substitute the lookup result in the readiness test. -/
theorem Query.readiness_of_source {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} {source : SourceRows}
    (found : query.source context database initial = some source) :
    query.readiness context database initial = query.readinessOn context source := by
  simp [Query.readiness, found]

/-- A clean single query with a bound window and no overflow has no failing run.
Proof sketch: reduce the source check and use the bound query's overflow result. -/
theorem Query.readiness_clean {context : EvalContext} {query bound : Query} {database : Database}
    {source : SourceRows} (found : query.source context database = some source)
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound)
    (safe : bound.overflowOutcome context source.rows = some false) (plain : source.fault = .none)
    (noMismatch : (query.run context source.rows).mismatch = false)
    (clean : (query.run context source.rows).fault = .none) :
    query.readiness context database = .noneFails := by
  rw [Query.readiness_of_source found]
  simp [Query.readinessOn, Query.readinessWith, plain, noMismatch, clean,
    Query.overflowOn, single, window, safe]

/-- A definite failing run requires a query without sources.
Proof sketch: read the first conjunct of the failure check. -/
theorem Query.sources_nil_of_mustFail {ctx : EvalContext} {q : Query} {rows : List (List Value)}
    (fails : q.mustFail ctx rows = true) : q.sources = [] := by
  simp only [Query.mustFail, Bool.and_eq_true, List.isEmpty_iff] at fails
  exact fails.1.1

/-- An ordinary SELECT checks overflow on the block with its bound window.
Proof sketch: select the noncompound arm and substitute the successful window binding. -/
theorem Query.overflowOn_of_bound {ctx : EvalContext} {q bound : Query} (rows : List (List Value))
    (single : q.compound = none) (window : q.bindWindow ctx.parameters = some bound) :
    q.overflowOn ctx rows = bound.overflowOutcome ctx rows := by
  simp [Query.overflowOn, single, window]

/-- Source faults, mismatch, overflow and function faults determine readiness in priority order.
Proof sketch: unfold the check on a completed run. -/
theorem Query.readinessWith_eq (context : EvalContext) (query : Query) (source : SourceRows) (run : QueryRun) :
    query.readinessWith context source run =
      if source.fault != .none || run.fault == .may then .refused
      else if run.mismatch then .fails .datatypeMismatch
      else match query.overflowOn context source.rows with
        | some true => .fails .integerOverflow
        | some false => if run.fault == .must then .fails .functionError else .noneFails
        | none => .refused := by rfl

/-- Nonaggregate queries skip the group overflow check. Proof sketch: the guard is false. -/
theorem Query.overflowOutcome_nonaggregate {q : Query} (simple : q.aggregate = false)
    (context : EvalContext) (rows : List (List Value)) : q.overflowOutcome context rows = some false := by
  simp [Query.overflowOutcome, simple]

/-- A faultless source and a certain compound that ends normally give a ready query.
Proof sketch: normal termination clears the compound fault and overflow flags. -/
theorem Query.readinessOn_compound {q : Query} {compound : Compound} {context : EvalContext}
    {source : SourceRows} (shape : q.compound = some compound) (clean : source.fault = .none)
    (ended : compound.ending context q (source.rows.headD []) = .done)
    (certain : (compound.combined context (source.rows.headD [])).2 = true) :
    q.readinessOn context source = .noneFails := by
  simp only [List.headD_eq_head?_getD] at ended certain
  simp [Query.readinessOn, Query.readinessWith, Query.overflowOn, shape, clean, Query.run,
    Query.compoundRun, ended, certain]

/-- The block coverage check excludes subqueries and compounds.
Proof sketch: compute the three conjuncts. -/
theorem Query.coveredWith_eq (query : Query) (subqueries : List Query) :
    query.coveredWith subqueries =
      (subqueries.isEmpty && query.compound.isNone && query.sources.all (!·.source.isSubquery)) := by rfl

/-- A table is never a nested query. Proof sketch: inspect the source constructor. -/
theorem Source.table_isSubquery (position : Nat) :
    (Source.table position).isSubquery = false := by rfl

end Belay.Sqlite.Model.Resolved
