module

public import Belay.Sqlite.Model.Execution.Claims.OutputModel
public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.TwoStateResultsLaws
import Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import Belay.Sqlite.Model.Query.Steps.ListingAgreementLaws
import Belay.Sqlite.Model.Query.Steps.PermittedLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputModel
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The cases of the output of a query (ADR 0017, S4): the first branch of
{name}`Belay.Sqlite.Model.Resolved.Query.outputOn` that applies, by the window mismatch, the
overflow and the failing function of the run of the query over its source rows. -/

namespace Belay.Sqlite.Model

/-- For every statement context and every linked answer selected by dispatch, the query
has the following output.

* An uncertain ending gives an unmodeled output.
* A window mismatch, an overflow, or a failing function gives its primary error code.
* Listed rankings give the output of {name}`Output.ofResults` on that list.
* Without a listing, the permitted output carries the canonical sample groups.

The hypothesis excludes block dispatch. The proof unfolds the effect, the permitted
sample and the listing on the same linked answer. -/
theorem Resolved.Query.outputOn_nested (q : Resolved.Query) (clock : Int) (counts : Counters)
    (ps : List Value) (db : Database) (subs : List Resolved.Query) (answer : Resolved.NestedAnswer)
    (selected : q.nestedAnswer subs (Resolved.statementContext clock counts ps db subs) db none
      (q.runOn clock counts ps db subs) = some answer) :
    q.outputOn clock counts ps db subs = match answer with
      | .refused => Output.unmodeled "the model gives no result for this query"
      | .mismatch => Output.error ExecutionError.datatypeMismatch.primaryCode
      | .overflow => Output.error ExecutionError.integerOverflow.primaryCode
      | .function => Output.error ExecutionError.functionError.primaryCode
      | .rows _ (some rs) => Output.ofResults rs
      | .rows sample none => Output.permitted (Bags.Ranked.canon (sample.groups.map
        Bags.Bag.ofList)) := by
  cases answer with
  | rows sample listing =>
    cases listing <;> simp [Resolved.Query.outputOn, dispatchedEffect, Resolved.Query.permittedOn_eq,
      Resolved.Query.possibleOn_eq, selected]
  | refused =>
    simp [Resolved.Query.outputOn, dispatchedEffect, Resolved.Query.permittedOn_eq,
      Resolved.Query.possibleOn_eq, selected]
  | mismatch | overflow | function =>
    simp [Resolved.Query.outputOn, dispatchedEffect, selected]

/-- For every query and statement data sent to the block evaluator with source rows {lit}`source`
and a bound
window {lit}`bound`, when the run of the query has no window mismatch, no overflow and a function
fault that is not {lean}`Fault.must` (it is {lean}`Fault.none` or {lean}`Fault.may`; this
theorem does not show that the query is ready), and the query has no permitted sample
({name}`Resolved.Query.permittedOn` gives none, for example when the query is listable,
{name}`Resolved.Query.permittedOn_of_listable`), the output of the query
({name}`Resolved.Query.outputOn`) is the output of the results that SQLite may give for the
bound query. Proof sketch: unfold the output; the four conditions take the last branch. -/
theorem Resolved.Query.outputOn_clean (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows) (bound : Resolved.Query)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (window : query.bindWindow parameters = some bound)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false)
    (overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false)
    (fault : (query.run (Resolved.statementContext clock counters parameters database subqueries)
      source.rows).fault ≠ .must)
    (listed : query.permittedOn clock counters parameters database subqueries = none) :
    query.outputOn clock counters parameters database subqueries =
      Output.ofResults (bound.possibleResults (Resolved.statementContext clock counters parameters database subqueries) source.rows) := by
  unfold Resolved.Query.outputOn
  rw [Resolved.Query.possibleOn_eq]
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, window, mismatch, overflow, fault, listed]

/-- For every block dispatch with source rows, a run with a window mismatch
gives the error of a datatype mismatch. Proof sketch: the first branch of the output. -/
theorem Resolved.Query.outputOn_mismatch (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = true) :
    query.outputOn clock counters parameters database subqueries =
      Output.error ExecutionError.datatypeMismatch.primaryCode := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, mismatch]

/-- For every block dispatch with source rows, a run with an overflow and no
window mismatch gives the error of an integer overflow. Proof sketch: the second branch of the
output. -/
theorem Resolved.Query.outputOn_overflow (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false)
    (overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = true) :
    query.outputOn clock counters parameters database subqueries =
      Output.error ExecutionError.integerOverflow.primaryCode := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, mismatch, overflow]

/-- For every block dispatch with source rows, a run with a failing function
and neither a window mismatch nor an overflow gives the error of a function. Proof sketch: the third
branch of the output. -/
theorem Resolved.Query.outputOn_function (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false)
    (overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false)
    (fault : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault = .must) :
    query.outputOn clock counters parameters database subqueries =
      Output.error ExecutionError.functionError.primaryCode := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, mismatch, overflow, fault]

/-- For every query and statement data whose query has source rows {lit}`source`, the output of the
query is an error ({name}`Output.isError`) exactly when the run has a window mismatch, an overflow
or a failing function. Assume block dispatch.
Proof sketch: the three error cases are {name}`Resolved.Query.outputOn_mismatch`,
{name}`Resolved.Query.outputOn_overflow` and {name}`Resolved.Query.outputOn_function`; in the last
case the output is a permitted result, or the bound window gives rows, which are no error
({name}`Output.isError_ofResults`), and a missing bound window gives {name}`Output.unmodeled`,
which is no error either. -/
theorem Resolved.Query.outputOn_isError (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source) :
    (query.outputOn clock counters parameters database subqueries).isError = true ↔
      ((query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = true ∨
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = true ∨
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault = .must) := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp only [found]
  by_cases mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = true
  · simp [mismatch, Output.isError]
  by_cases overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = true
  · simp [mismatch, overflow, Output.isError]
  by_cases fault : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault = .must
  · simp [mismatch, overflow, fault, Output.isError]
  have mismatch' := Bool.eq_false_iff.mpr mismatch
  have overflow' := Bool.eq_false_iff.mpr overflow
  rcases query.permittedOn clock counters parameters database subqueries with _ | sample
  case some => simp [mismatch', overflow', fault, Output.isError]
  rcases query.possibleOn clock counters parameters database subqueries with _ | results
  · simp [mismatch', overflow', fault, Output.isError]
  · have noError := Output.isError_ofResults results
    simp [mismatch', overflow', fault, noError]

/-! The output of a query that the meaning covers and that the readiness check finds ready
(ADR 0035, D9): the model describes it, and its output is the permitted sample of the meaning or
the list of the canonical forms of all results of the meaning. So a proof about such a query reads
the meaning and does not split on the form of the output. -/

open Belay.Sqlite.Model.Bags

/-- For each query, clock value, counters, values, database and subqueries such that the meaning
covers the statement ({name}`Resolved.Query.coveredWith`), an empty subquery list implies
that the root expressions contain no subquery ({name}`Resolved.Query.withoutExpressionSubqueries`),
and the readiness check in the statement context
({name}`Resolved.statementContext`) gives {name}`Resolved.Readiness.noneFails`:

* the model describes the statement ({name}`Resolved.Query.described`), and
* the output of the query ({name}`Resolved.Query.outputOn`) is one of these two:
  - {name}`Output.permitted` of the sample that {name}`Resolved.Query.permittedOn` gives;
  - {name}`Output.ofResults` of a list of results whose canonical forms
    ({name}`Bags.Ranked.canon`) are exactly the canonical forms of the results that the meaning
    of the query ({name}`Resolved.Query.meaning`) permits.

Proof sketch: the readiness check gives source rows, and with the default certificate no fault,
no overflow and no mismatch ({name}`Resolved.Query.readinessOn_noneFails`); without a mismatch the
window binds ({name}`Resolved.Query.binds_of_run`). Without a sample the query is listable, so
the listing law ({name}`Resolved.Query.mem_possibleResults_iff_meaning`) gives the results. -/
theorem Resolved.Query.outputOn_of_noneFails {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query}
    (linked : subqueries = [] → query.withoutExpressionSubqueries = true)
    (covered : query.coveredWith subqueries = true)
    (ready : query.readiness
      (Resolved.statementContext clock counters parameters database subqueries) database =
        .noneFails) :
    query.described clock counters parameters database subqueries = true ∧
      ((∃ sample, query.permittedOn clock counters parameters database subqueries = some sample ∧
          query.outputOn clock counters parameters database subqueries = .permitted sample) ∨
        ∃ results, query.outputOn clock counters parameters database subqueries =
            Output.ofResults results ∧
          ∀ result, (∃ listed ∈ results, listed.canon = result) ↔
            ∃ meant, query.meaning
                (Resolved.statementContext clock counters parameters database subqueries)
                database none subqueries meant ∧ meant.canon = result) := by
  have coveredParts := covered
  simp only [Resolved.Query.coveredWith_eq, Bool.and_eq_true, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at coveredParts
  obtain ⟨⟨rfl, simple⟩, plain⟩ := coveredParts
  have fallback (ran) := Resolved.Query.nestedAnswer_nil query
    (Resolved.statementContext clock counters parameters database []) database none ran (Resolved.statementContext_aggregates _ _ _ _ _ _)
  have readyAgain := ready
  rw [Resolved.Query.readiness_eq] at readyAgain
  cases found : query.source (Resolved.statementContext clock counters parameters database [])
      database none with
  | none => simp only [found] at readyAgain; cases readyAgain
  | some source =>
  simp only [found] at readyAgain
  have arranges := Resolved.BlockCertificate.arrangesGroups_of_valid
    (Resolved.BlockCertificate.valid_default
      (Resolved.statementContext clock counters parameters database []) query source.rows)
  obtain ⟨_, fault, overflow, mismatch⟩ := Resolved.Query.readinessOn_noneFails readyAgain arranges
  obtain ⟨bound, bound_found⟩ := Option.isSome_iff_exists.mp (Resolved.Query.binds_of_run
    (Resolved.statementContext clock counters parameters database []) source.rows {} simple
    mismatch)
  have bound_parameters : query.bindWindow parameters = some bound := by
    simpa only [Resolved.statementContext_parameters] using bound_found
  have structural := Resolved.Query.readerRoot_nil query
    (Resolved.statementContext clock counters parameters database []) (Resolved.statementContext_aggregates _ _ _ _ _ _)
  have ran : query.runOn clock counters parameters database [] =
      some (source, query.run (Resolved.statementContext clock counters parameters database [])
        source.rows) := by
    simp only [Resolved.Query.runOn_eq, found, Option.map_some]
  refine ⟨?_, ?_⟩
  · rw [Resolved.Query.readinessOn_eq] at readyAgain
    simp only [Resolved.Query.described_eq, Resolved.Query.readyWith_eq, ran, Option.all_some,
      Resolved.Query.nestedSubqueries_simple _ _ simple, readyAgain, fallback]
    simp [Resolved.subqueriesPlain_nil, covered]
  unfold Resolved.Query.outputOn
  rw [ran]
  simp only [fallback, dispatchedEffect, queryEffect]
  simp only [mismatch, overflow, fault, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
    reduceCtorEq]
  cases sampled : query.permittedOn clock counters parameters database [] with
  | some sample => exact Or.inl ⟨sample, rfl, rfl⟩
  | none =>
  right
  have listable : query.listable (Resolved.statementContext clock counters parameters database [])
      database none = true := by
    cases listed : query.listable
        (Resolved.statementContext clock counters parameters database []) database none
    · rw [Resolved.Query.permittedOn_eq] at sampled
      simp only [fallback, covered, ready, listed] at sampled
      simp [-Resolved.statementContext_nil] at sampled
      cases sampled.symm.trans found
    · rfl
  refine ⟨bound.possibleResults (Resolved.statementContext clock counters parameters database [])
    source.rows, ?_, fun result => ?_⟩
  · simp only [Resolved.Query.possibleOn_eq, fallback, found, Option.bind_some,
    bound_parameters,
      Option.map_some]
  constructor
  · rintro ⟨listed, member, rfl⟩
    obtain ⟨meant, meaning, rfl⟩ :=
      (Resolved.Query.mem_possibleResults_iff_meaning (subs := []) simple (by simp [linked rfl]) plain found bound_found listable
        listed structural).mp member
    exact ⟨meant, meaning, (Ranked.canon_canon meant).symm⟩
  · rintro ⟨meant, meaning, rfl⟩
    refine ⟨meant.canon, ?_, Ranked.canon_canon meant⟩
    exact (Resolved.Query.mem_possibleResults_iff_meaning (subs := []) simple (by simp [linked rfl]) plain found bound_found listable
      _ structural).mpr ⟨meant, meaning, rfl⟩

/-! Equivalence compares the observable lists of each successful query. -/

/-- Each output with its statement's meaning is equivalent to itself. Proof sketch: each
observation agrees with itself. -/
theorem Output.Equivalent.refl (permits : Bags.Ranked (List Value) → Prop) (output : Output) :
    output.Equivalent permits permits output := ⟨rfl, fun _ => Iff.rfl⟩

/-- Equal outputs with the same meaning are equivalent. Proof sketch: substitute the equality. -/
theorem Output.Equivalent.of_eq (permits : Bags.Ranked (List Value) → Prop) {first second : Output}
    (equal : first = second) : first.Equivalent permits permits second :=
  equal ▸ Output.Equivalent.refl permits first

/-- Equivalent observations are equivalent in the reverse direction, with each output's own
predicate. Proof sketch: reverse both observation equalities. -/
theorem Output.Equivalent.symm {left right : Bags.Ranked (List Value) → Prop}
    {first second : Output} (same : first.Equivalent left right second) :
    second.Equivalent right left first := ⟨same.1.symm, fun list => (same.2 list).symm⟩

/-- If the first two observations and the last two observations are equivalent, the first and
last are equivalent. Proof sketch: compose both observation equalities. -/
theorem Output.Equivalent.trans {left middle right : Bags.Ranked (List Value) → Prop}
    {first second third : Output} (a : first.Equivalent left middle second)
    (b : second.Equivalent middle right third) : first.Equivalent left right third :=
  ⟨a.1.trans b.1, fun list => (a.2 list).trans (b.2 list)⟩

/-- For a fixed meaning, output equivalence is reflexive, symmetric and transitive.
Proof sketch: use the three observation laws. -/
theorem Output.equivalent_equivalence (permits : Bags.Ranked (List Value) → Prop) :
    Equivalence (Output.Equivalent permits permits) :=
  ⟨Output.Equivalent.refl permits, Output.Equivalent.symm, Output.Equivalent.trans⟩

/-- Two single ranked results are equivalent exactly when their canonical forms agree.
Proof sketch: two rankings permit the same lists exactly when their canonical forms agree. -/
theorem Output.equivalent_rows_iff (left right : Bags.Ranked (List Value) → Prop)
    (first second : Bags.Ranked (List Value)) :
    (Output.rows first).Equivalent left right (.rows second) ↔ first.canon = second.canon := by
  rw [← Bags.Ranked.arrange_eq_iff_canon]
  exact ⟨fun same => Bags.ND.ext same.2, fun same =>
    ⟨rfl, fun list => iff_of_eq (congrFun same list)⟩⟩

/-- An unordered pair and a choice of its two orders permit the same lists, although the
outputs differ. Proof sketch: the arrangements of the pair are its two orders. -/
theorem Output.equivalent_not_equal (left right : Bags.Ranked (List Value) → Prop) :
    (Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]]).Equivalent left right
        (.oneOf [orderedResult [[.integer 1], [.integer 2]],
          orderedResult [[.integer 2], [.integer 1]]]) ∧
      Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]] ≠
        .oneOf [orderedResult [[.integer 1], [.integer 2]],
          orderedResult [[.integer 2], [.integer 1]]] := by
  have same := (Bags.equivalent_but_canonical_results_differ (α := List Value)
    (a := [.integer 1]) (b := [.integer 2]) (by simp)).1
  refine ⟨⟨rfl, fun list => ?_⟩, Output.noConfusion⟩
  have reads := congrFun same list
  simp only [Bags.observe_pure] at reads
  simp only [Output.Permits, List.mem_cons, List.not_mem_nil, or_false, orderedResult, List.map]
  rw [reads]
  exact Bags.observe_iff _ _

end Belay.Sqlite.Model
