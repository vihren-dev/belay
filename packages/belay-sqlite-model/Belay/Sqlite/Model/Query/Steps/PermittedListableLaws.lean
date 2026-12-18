module

public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLevelRealizationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStructureLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun

public section

set_option doc.verso true

/-! Premises under which a query statement has no permitted output
({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn`): the query is listable on each list of
its source rows. A query that is not an aggregate query is listable when its {lit}`DISTINCT` is
certain. -/

namespace Belay.Sqlite.Model

/-- For each context, query that is not an aggregate query, and list of source rows on which the
{lit}`DISTINCT` test of the evaluator ({name}`Resolved.Query.distinctRecordsCertain`) is true:
the query is listable on the rows ({name}`Resolved.Query.listableOn`). A query without
{lit}`DISTINCT` passes the test on all rows. Proof sketch: {name}`Resolved.Query.listableOn`;
the decision of the test of the records step is true without aggregates
({name}`Resolved.recordsCertainOf`). -/
theorem Resolved.Query.listableOn_of_ungrouped {context : Resolved.EvalContext}
    {query : Resolved.Query} {rows : List (List Value)} (aggregate : query.aggregate = false)
    (certain : query.distinctRecordsCertain context rows = true) :
    query.listableOn context rows = true := by
  rw [Resolved.Query.listableOn, certain, Bool.and_true]
  have head : query.headCertain context rows = true :=
    Resolved.recordsCertain_of_not_aggregate aggregate _
  rw [head, Bool.or_true]

/-- For each query statement: if for each source rows {lit}`source` that the sources of the query
give in the context of the statement ({name}`Resolved.statementContext`), the query is listable on
the rows of {lit}`source` ({name}`Resolved.Query.listableOn`), then
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Bags.Ranked (List Value)))`.
When the sources of the query give {lean}`(none : Option Resolved.SourceRows)`, the premise
requires nothing; source rows with no row still need the test on the empty list. A query without aggregates whose
{lit}`DISTINCT` is certain is listable ({name}`Resolved.Query.listableOn_of_ungrouped`). Proof
sketch: with source rows the query is listable over the database
({name}`Resolved.Query.listable`); without them the readiness check refuses. Assume block dispatch.
-/
theorem Resolved.Query.permittedOn_of_listableOn {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listable : ∀ source, query.source
      (Resolved.statementContext clock counters parameters database subqueries initial) database
        initial = some source →
      query.listableOn
        (Resolved.statementContext clock counters parameters database subqueries initial)
        source.rows = true)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  unfold Resolved.Query.permittedOn Resolved.Query.readiness Resolved.Query.listable
  simp only [branch]
  cases found : query.source
      (Resolved.statementContext clock counters parameters database subqueries initial) database
        initial with
  | none => simp
  | some source => simp [listable source found]

/-! Realizing a permitted ranking with a checked expression certificate. -/

namespace Resolved
open Bags

/-- Every valid root certificate succeeds, and every valid table has successful reads
on all enclosing rows. An empty descriptor list imposes no read condition. -/
def ExpressionRoot.Success {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : Prop :=
  p.AllSucceed base db initial ∧
  ∀ t : ExpressionTable p, t.Valid base db initial → p.ReadsSucceed base db initial t

/-- If the dispatcher checks total reads and observes a successful readiness ending,
every valid certificate and its table satisfy the success conditions. Apply the two
guarantees independently. -/
theorem ExpressionRoot.success_of_readiness {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (total : p.totalReads base db initial = true)
    (ready : p.readiness base db initial = some .done) : p.Success base db initial :=
  ⟨p.allSucceed_of_readiness base db initial ready, p.readsSucceed_of_total base db initial total⟩

/-- Under universal root and read success, each permitted ranking has a valid certificate.
Its run ends successfully and gives a ranking with the same canonical form. Without
readers or inherited aggregates, use structural completeness. Otherwise, realize the
finite demands of the selected root derivation first, then choose its structural witness. -/
theorem ExpressionRoot.complete {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (success : p.Success base db initial)
    {rank : Ranked (List Value)} (allowed : p.meaning base db initial rank) :
    ∃ c r, p.Valid base db initial c ∧ p.run base db initial c = some r ∧
      r.ending = .done ∧ r.hasRanking = true ∧ r.ranked.canon = rank.canon := by
  by_cases plain : (p.expansion.bodies.isEmpty && base.aggregates.isEmpty) = true
  · obtain ⟨empty, fresh⟩ := Bool.and_eq_true_iff.mp plain
    obtain ⟨c, r, valid, ran, done_, ranked, eq⟩ := p.complete_without_readers base db initial
      (List.isEmpty_iff.mp empty) (List.isEmpty_iff.mp fresh) success.1 allowed
    exact ⟨c, r, valid, ran, done_, ranked, congrArg Ranked.canon eq⟩
  · simp only [meaning, plain] at allowed
    obtain ⟨ls, perm, sel⟩ := allowed
    let update := fun a : EvalContext => { a with aggregates := base.aggregates }
    obtain ⟨rows, keep⟩ := Occurrences.demand_head base db initial none ls update
      (fun a b row h => ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2⟩) sel
    obtain ⟨t, valid, _, same⟩ := p.realize_levels base db initial success.2 _ ls perm rows
    let stack := p.levels base db initial t p.subs.length
    have allowed' := keep stack ((p.levels_length ..).trans (permitted_length perm).symm) same
    obtain ⟨a, picked⟩ := Occurrences.complete_head _ db initial none (some stack.tail) allowed'
    let c : p.Cert := (a, t)
    have rep : represents (p.run base db initial c) rank := by
      unfold run
      rw [ite_eq_right plain]
      exact picked
    have ok : p.Valid base db initial c := ⟨valid, by
      rw [Option.all_eq_true]; exact fun r hr => (rep r hr).1⟩
    obtain ⟨r, ran, ranked, done_⟩ := success.1 c ok
    exact ⟨c, r, ok, ran, done_, ranked, congrArg Ranked.canon ((rep r ran).2 ranked)⟩

/-- Under universal root and read success, every permitted ranking has a certificate
that passes the Level 1 check for it. Apply {name}`ExpressionRoot.check_iff` to the
successful run from {name}`ExpressionRoot.complete`. -/
theorem ExpressionRoot.check_complete {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (success : p.Success base db initial)
    {rank : Ranked (List Value)} (allowed : p.meaning base db initial rank) :
    ∃ c, p.check base db initial c rank = true := by
  obtain ⟨c, r, valid, ran, done_, ranked, eq⟩ := p.complete base db initial success allowed
  exact ⟨c, (p.check_iff ..).mpr ⟨valid, r, ran, ranked, done_, eq⟩⟩

end Resolved

end Belay.Sqlite.Model
