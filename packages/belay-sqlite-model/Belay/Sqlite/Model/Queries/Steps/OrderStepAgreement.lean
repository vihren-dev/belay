import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateLaws
import Belay.Sqlite.Model.Queries.Steps.OrderSteps
import Belay.Sqlite.Model.Queries.Evaluation.QueryRun
import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateValidity

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The tail of a block agrees with the evaluator

For a query that is not compound, the result rows of the evaluator ({name}`Query.results`) with
a certificate are the rows of the run of the tail ({name}`Query.orderTail`) on the records with
the choice {lit}`(certificate.distinct, certificate.ties)`, in order. The statement is over the
records ({name}`records`), so a step for the groups can give them. A valid certificate gives a
valid choice, and each valid choice comes from a valid certificate with the same groups. The
default certificate gives the default choice, so the sample of the tail is the rows of today.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each tie relation, list of arrangements and records: {name}`arrangeTies` is the
concatenation of the tie groups arranged by {name}`Ranked.arrangeGroups`
({name}`arrangeTies_eq`). -/
theorem arrangeTies_eq_arrangeGroups (tie : Record → Record → Bool) (ties : List (List Record))
    (sorted : List Record) :
    arrangeTies tie ties sorted =
      (Ranked.arrangeGroups ties (Ranked.tieGroups tie sorted)).flatten :=
  arrangeTies_eq tie ties sorted

/-- For each context, query that is not compound, source rows and certificate: the records that
the sort reads ({name}`Query.uniqueRecords`) are the run of the DISTINCT step on the records with
the choice {lit}`certificate.distinct`.
Proof sketch: without the compound case, {name}`Query.uniqueRecords` has one case for each case
of DISTINCT, and in each case the evaluator and the step are equal by definition. -/
theorem Query.uniqueRecords_eq (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) (simple : query.compound = none) :
    query.uniqueRecords context rows certificate =
      (Step.distinctOr (query.distinct.map sameRecord)).stepWith
        (records context query (filtered context query rows) certificate) certificate.distinct := by
  unfold Query.uniqueRecords
  rw [simple]
  cases query.distinct <;> rfl

/-- For each context, query that is not compound, source rows and certificate, valid or not: the
result rows of the evaluator are the rows of the run of the tail on the records with the choice
{lit}`(certificate.distinct, certificate.ties)`, in order.
Proof sketch: the records of the sort are the DISTINCT run ({name}`Query.uniqueRecords_eq`);
the arranged sort is the concatenation of the arranged tie groups
({name}`arrangeTies_eq_arrangeGroups`); the drop and the take are the slice; and the rows of the
tail run are the projected slice ({name}`Step.orderTail_flatten`). -/
theorem Query.results_eq_orderTail (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) (simple : query.compound = none) :
    query.results context rows certificate =
      (query.orderTail.stepWith (records context query (filtered context query rows) certificate)
        (certificate.distinct, certificate.ties)).flatten := by
  rw [Query.orderTail, Step.orderTail_flatten, ← query.uniqueRecords_eq context rows certificate
    simple, Query.results, arrangeTies_eq_arrangeGroups]
  cases query.limit <;> rfl

/-- For each context, query, source rows and certificate: when the query is not compound and
its OFFSET and LIMIT bind to the query {lit}`bound` ({name}`Query.bindWindow`), the rows of the
run ({name}`Query.run`) are the rows of the tail of {lit}`bound` on its records.
Proof sketch: {name}`Query.bindWindow_some` keeps the compound part, so
{name}`Query.results_eq_orderTail` applies to {lit}`bound`. -/
theorem Query.run_rows_eq_orderTail (context : EvalContext) (query bound : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) (simple : query.compound = none)
    (found : query.bindWindow context.parameters = some bound) :
    (query.run context rows certificate).rows =
      (bound.orderTail.stepWith (records context bound (filtered context bound rows) certificate)
        (certificate.distinct, certificate.ties)).flatten := by
  have boundSimple : bound.compound = none := by
    obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
    exact simple
  rw [← bound.results_eq_orderTail context rows certificate boundSimple]
  simp only [Query.run, simple, found]

/-- For each context, query that is not compound, source rows and certificate: the result rows
are an arrangement of the ranking that the run of the tail shows
({name}`Ranked.arrange_map_ofList`). So the evaluator gives a list that the shown ranking
permits. -/
theorem Query.results_arrange_orderTail (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) (simple : query.compound = none) :
    (query.orderTail.shown (query.orderTail.stepWith
      (records context query (filtered context query rows) certificate)
        (certificate.distinct, certificate.ties))).arrange
      (query.results context rows certificate) := by
  rw [query.results_eq_orderTail context rows certificate simple]
  exact Ranked.arrange_map_ofList _

/-- For each context, query that is not compound and source rows: the default certificate gives
the default choice of the tail, so the result rows of today are the rows of the sample of the tail
on the records ({name}`Step.orderTail_default`). -/
theorem Query.results_default_eq_sample (context : EvalContext) (query : Query)
    (rows : List (List Value)) (simple : query.compound = none) :
    query.results context rows {} =
      (query.orderTail.sample
        (records context query (filtered context query rows) {})).flatten := by
  rw [query.results_eq_orderTail context rows {} simple, Step.sample, Query.orderTail,
    Step.orderTail_default]

/-- For each context, query, source rows and certificate: if the certificate
is valid ({name}`BlockCertificate.Valid`), then its choice of the tail is valid on the records.
Proof sketch: a valid choice of the tail is a valid DISTINCT choice
({name}`Step.orderTail_valid_iff`, {name}`Step.distinctOr_valid_iff`); a valid certificate has a
DISTINCT arrangement only for {lit}`SELECT DISTINCT`, and it is a permutation of the records. -/
theorem Query.orderTail_valid_of_valid (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate)
    (valid : certificate.Valid context query rows) :
    query.orderTail.valid (records context query (filtered context query rows) certificate)
      (certificate.distinct, certificate.ties) = true := by
  rw [Query.orderTail, Step.orderTail_valid_iff, Step.distinctOr_valid_iff]
  exact .inr fun arranged mem => (valid.2.1 arranged mem).2.2

end Belay.Sqlite.Model.Resolved
