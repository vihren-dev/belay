import Belay.Sqlite.Model.Programs.Claims.QueryOutputOn
import Belay.Sqlite.Model.Programs.Claims.OutputResultsLaws
import Belay.Sqlite.Model.Schema.Dispatch.PermittedOutput
import Belay.Sqlite.Model.Schema.Dispatch.PossibleResults
import Belay.Sqlite.Model.Queries.Steps.BlockListingDistinct

set_option doc.verso true

/-! The output of a query that the meaning covers and that the readiness check finds ready
(ADR 0035, D9): the model describes it, and its output is the permitted sample of the meaning or
the list of the canonical forms of all results of the meaning. So a proof about such a query reads
the meaning and does not split on the form of the output. -/

namespace Belay.Sqlite.Model

open Belay.Sqlite.Model.Bags

/-- For each context, query that is not compound and has no derived source, database and initial
database on which the readiness check ({name}`Resolved.Query.readiness`) gives
{name}`Resolved.Readiness.noneFails`: the meaning of the query permits the ranked result of the
run with the default certificate ({name}`Resolved.Query.rankedRunIn`). So the meaning permits at
least one result. Proof sketch: the default certificate is valid
({name}`Resolved.BlockCertificate.valid_default`) and does not fail
({name}`Resolved.Query.certificateFails_of_noneFails`); then soundness
({name}`Resolved.Query.sound`). -/
theorem Resolved.Query.meaning_of_noneFails {context : Resolved.EvalContext}
    {query : Resolved.Query} {database : Database} {initial : Option Database}
    (simple : query.compound = none) (plain : query.sources.all (!·.source.isSubquery) = true)
    (ready : query.readiness context database initial = .noneFails) :
    query.meaning context database initial (query.rankedRunIn context database initial {}) := by
  have valid : Resolved.BlockCertificate.ValidIn context query database initial {} :=
    fun source _ => Resolved.BlockCertificate.valid_default _ query source.rows
  exact Resolved.Query.sound simple plain {} valid
    (Resolved.Query.certificateFails_of_noneFails ready {} valid)

/-- For each query, clock value, counters, values, database and subqueries such that the meaning
covers the statement ({name}`Resolved.Query.coveredWith`) and the readiness check in the context
of the statement ({name}`Resolved.statementContext`) gives {name}`Resolved.Readiness.noneFails`:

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
    {subqueries : List Resolved.Query} (covered : query.coveredWith subqueries = true)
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
                database none meant ∧ meant.canon = result) := by
  have coveredParts := covered
  simp only [Resolved.Query.coveredWith, Bool.and_eq_true, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at coveredParts
  obtain ⟨⟨rfl, simple⟩, plain⟩ := coveredParts
  have readyAgain := ready
  unfold Resolved.Query.readiness at readyAgain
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
  have bound_parameters : query.bindWindow parameters = some bound := bound_found
  have ran : query.runOn clock counters parameters database [] =
      some (source, query.run (Resolved.statementContext clock counters parameters database [])
        source.rows) := by
    simp only [Resolved.Query.runOn, found, Option.map_some]
  refine ⟨?_, ?_⟩
  · unfold Resolved.Query.readinessOn at readyAgain
    simp only [Resolved.Query.described, Resolved.Query.readyWith, ran, Option.all_some,
      Resolved.Query.nestedSubqueries, simple, readyAgain]
    simp [Resolved.subqueriesPlain, covered]
  unfold Resolved.Query.outputOn
  rw [ran]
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
    · unfold Resolved.Query.permittedOn at sampled
      simp only [covered, ready, listed] at sampled
      simp at sampled
    · rfl
  refine ⟨bound.possibleResults (Resolved.statementContext clock counters parameters database [])
    source.rows, ?_, fun result => ?_⟩
  · simp only [Resolved.Query.possibleOn, found, Option.bind_some, bound_parameters,
      Option.map_some]
  constructor
  · rintro ⟨listed, member, rfl⟩
    obtain ⟨meant, meaning, rfl⟩ :=
      (Resolved.Query.mem_possibleResults_iff_meaning simple plain found bound_found listable
        listed).mp member
    exact ⟨meant, meaning, (Ranked.canon_canon meant).symm⟩
  · rintro ⟨meant, meaning, rfl⟩
    refine ⟨meant.canon, ?_, Ranked.canon_canon meant⟩
    exact (Resolved.Query.mem_possibleResults_iff_meaning simple plain found bound_found listable
      _).mpr ⟨meant, meaning, rfl⟩

end Belay.Sqlite.Model
