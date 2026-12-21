module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import Belay.Sqlite.Model.Query.Eval.TwoStateResultsLaws
import Belay.Sqlite.Model.Query.Steps.BlockListingDistinctLaws
import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.StatementOutput

public section

set_option doc.verso true

/-! The output of a query that the meaning covers and that the readiness check finds ready
(ADR 0035, D9): the model describes it, and its output is the permitted sample of the meaning or
the list of the canonical forms of all results of the meaning. So a proof about such a query reads
the meaning and does not split on the form of the output. -/

namespace Belay.Sqlite.Model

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
      simp at sampled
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

end Belay.Sqlite.Model
