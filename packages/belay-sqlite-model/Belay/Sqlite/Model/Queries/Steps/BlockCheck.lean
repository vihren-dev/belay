import Belay.Sqlite.Model.Queries.Steps.BlockLaws
import Belay.Sqlite.Model.Certificates.Search

set_option doc.verso true

/-!
# The check with a certificate for one query block over source rows

{lit}`Query.checkOn` decides for a query block over a list of source rows whether a certificate
shows a ranked result (ADR 0035, D7): the certificate is valid, the run with it does not fail, and
the canonical form of its ranked result is the canonical form of the given result. When the check
is true, the meaning of the block permits a result with the same canonical form
({lit}`Query.checkOn_sound`). When no valid certificate with that result fails, each permitted
result has a certificate that passes ({lit}`Query.checkOn_complete`). The check over a database,
the Level 1 check, is in {lit}`BlockCheckIn.lean`.

The check is the generic check of a step ({lit}`Step.checkWith`) on a step whose choice is the
certificate and whose run is the pair of the failure and the ranked result. This step has no law
({lit}`Step.Lawful`): the meaning need not permit the ranked result of a certificate that fails.
So the laws of the check come from the laws over source rows ({lit}`Query.meaningOn_rankedRun`,
{lit}`Query.exists_certificate_of_meaningOn`), not from {lit}`Step.checkWith_sound`.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- Whether two ranked results have the same canonical form ({name}`Ranked.canon`). Two ranked
results permit the same lists exactly then. -/
def sameCanon {α : Type} [DecidableEq α] [DecidableEq (Bag α)] (first second : Ranked α) : Bool :=
  first.canon == second.canon

/-- For all ranked results {lit}`first` and {lit}`second`: {name}`sameCanon` is true exactly when
their canonical forms are equal. Proof sketch: the Boolean equality of a decidable equality. -/
theorem sameCanon_iff {α : Type} [DecidableEq α] [DecidableEq (Bag α)] (first second : Ranked α) :
    sameCanon first second = true ↔ first.canon = second.canon := by
  simp [sameCanon]

/-- Whether a run of a query fails: its fault is not {lean}`Fault.none`, it overflows, or it is a
mismatch. -/
def QueryRun.failed (run : QueryRun) : Bool :=
  run.fault != .none || run.overflow || run.mismatch

/-- The step of the check over source rows: its input is the list of source rows, its choice is a
block certificate, valid as {name}`BlockCertificate.valid` decides, and its run is whether the run
of the query fails ({name}`QueryRun.failed`) with the ranked result of the run
({name}`Query.rankedRun`). Its meaning is {name}`Query.meaningOn`. The step has no law. -/
def Query.checkStepOn (context : EvalContext) (query : Query) :
    Step (List (List Value)) BlockCertificate (Bool × Ranked (List Value)) (Bag (List Value))
      (Ranked (List Value)) where
  form := Bag.ofList
  shown := Prod.snd
  meaning := query.meaningOn context
  valid rows certificate := certificate.valid context query rows
  default _ := {}
  stepWith rows certificate :=
    ((query.run context rows certificate).failed, query.rankedRun context rows certificate)

/-- The check with a certificate over source rows ({name}`Step.checkWith` of
{name}`Query.checkStepOn`): the certificate is valid for the rows, the run with it does not fail,
and its ranked result has the canonical form of {lit}`result`. -/
def Query.checkOn (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) (result : Ranked (List Value)) : Bool :=
  (query.checkStepOn context).checkWith Prod.fst sameCanon rows certificate result

/-- For each context, query, source rows, certificate and ranked result: the check over the rows is
true exactly when
- the certificate is valid for the rows ({name}`BlockCertificate.Valid`),
- the run with the certificate does not fail ({name}`QueryRun.failed`), and
- the canonical form of the ranked result of the run is the canonical form of {lit}`result`.

Proof sketch: by definition, with {name}`BlockCertificate.valid_iff` and {name}`sameCanon_iff`. -/
theorem Query.checkOn_iff (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) (result : Ranked (List Value)) :
    query.checkOn context rows certificate result = true ↔
      certificate.Valid context query rows ∧ (query.run context rows certificate).failed = false ∧
        (query.rankedRun context rows certificate).canon = result.canon := by
  simp only [Query.checkOn, Step.checkWith, Query.checkStepOn, Bool.and_eq_true, Bool.not_eq_true',
    BlockCertificate.valid_iff, sameCanon_iff, and_assoc]

/-- Soundness of the check over source rows: for each context, query that is not compound, source
rows, certificate and ranked result {lit}`result` on which the check is true: the meaning of the
bag of the rows permits a ranked result whose canonical form is the canonical form of
{lit}`result`. The proof reads from the failure only that the run is not a mismatch.
Proof sketch: the run is not a mismatch, so the window binds ({name}`Query.binds_of_run`), and
{name}`Query.meaningOn_rankedRun` permits the ranked result of the run. -/
theorem Query.checkOn_sound {context : EvalContext} {query : Query} {rows : List (List Value)}
    {certificate : BlockCertificate} {result : Ranked (List Value)} (simple : query.compound = none)
    (check : query.checkOn context rows certificate result = true) :
    ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
      permitted.canon = result.canon := by
  obtain ⟨valid, notFailed, same⟩ := (Query.checkOn_iff ..).mp check
  simp only [QueryRun.failed, Bool.or_eq_false_iff] at notFailed
  exact ⟨_, Query.meaningOn_rankedRun simple
    (Query.binds_of_run context rows certificate simple notFailed.2) valid, same⟩

/-- Completeness of the check over source rows: for each context, query that is not compound,
source rows and ranked result such that
- the meaning of the bag of the rows permits the result, and
- no valid certificate whose ranked result ({name}`Query.rankedRun`) is equal to the result fails:

some certificate passes the check of the result. A valid certificate with another ranked result
can fail.
Proof sketch: {name}`Query.exists_certificate_of_meaningOn` gives a valid certificate with this
ranked result, and the premise excludes its failure. -/
theorem Query.checkOn_complete {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Ranked (List Value)} (simple : query.compound = none)
    (permitted : query.meaningOn context (Bag.ofList rows) result)
    (noFailure : ∀ certificate, certificate.Valid context query rows →
      query.rankedRun context rows certificate = result →
      (query.run context rows certificate).failed = false) :
    ∃ certificate, query.checkOn context rows certificate result = true := by
  obtain ⟨certificate, valid, same⟩ := Query.exists_certificate_of_meaningOn simple permitted
  exact ⟨certificate, (Query.checkOn_iff ..).mpr ⟨valid, noFailure _ valid same, by rw [same]⟩⟩

/-- For each context, query that is not compound, source rows, ranked result {lit}`result`, limit,
list of candidate certificates and certificate {lit}`c`: if the bounded search with the check over
the rows ({name}`Step.searchWith` of {name}`Query.checkStepOn`) finds {lit}`c`, then the meaning of
the bag of the rows permits a ranked result whose canonical form is the canonical form of
{lit}`result`. The theorem holds for each list of candidates, so also for the proposals of each
finder, with errors or not.
Proof sketch: the found certificate passes the check ({name}`search_found`), and
{name}`Query.checkOn_sound`. -/
theorem Query.searchWithOn_found {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {limit : Nat}
    {candidates : List BlockCertificate} {c : BlockCertificate} (simple : query.compound = none)
    (found : (query.checkStepOn context).searchWith Prod.fst sameCanon rows result limit
      candidates = .found c) :
    ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
      permitted.canon = result.canon :=
  Query.checkOn_sound simple (search_found _ limit candidates found).2

end Belay.Sqlite.Model.Resolved
