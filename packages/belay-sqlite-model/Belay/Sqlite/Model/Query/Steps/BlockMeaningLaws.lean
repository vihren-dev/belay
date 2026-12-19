module

import Belay.Sqlite.Model.Bags.ArrangeGroupsLaws
import Belay.Sqlite.Model.Bags.SliceLaws
import Belay.Sqlite.Model.Bags.TieGroupsApart
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.RankedRun

public section

set_option doc.verso true

/-!
# The meaning of one query block over its source rows

{lit}`Query.meaningOn context query rows` applies the block relation to a bag of source rows.
It binds the window to the values of the context as {lit}`Query.run` does. When
{lit}`Query.bindWindow` gives no query, the meaning permits no result; for a query that is not
compound, the run is then a mismatch.
{lit}`Query.rankedResults` is the ranked result that the evaluator computes with a certificate:
its tie groups after the window, each as a bag. The theorems of ADR 0035, D1 hold over a list of
source rows for each query that is not compound: when the window binds, each valid certificate
gives a permitted result; each permitted result comes from a valid certificate; and when the
window binds, the default certificate gives a permitted result of which the rows of the run are an
arrangement.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context, query, source rows and certificate, valid or not, compound or not: the
result rows of the evaluator ({name}`Query.results`) are an arrangement of the ranked result
({name}`Query.rankedResults`).
Proof sketch: the arranged sort is the concatenation of the arranged tie groups
({name}`arrangeTies_eq`), the drop and the take are the slice of the concatenation
({name}`Ranked.flatten_windowLists`), and a list of lists is an arrangement of their bags
({name}`Ranked.arrange_map_ofList`). -/
theorem Query.rankedResults_arrange (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) :
    (query.rankedResults context rows certificate).arrange
      (query.results context rows certificate) := by
  have lists : query.results context rows certificate = ((Ranked.windowLists query.offset
      query.limit (Ranked.arrangeGroups certificate.ties (Ranked.rankLists query.recordOrder
        (query.uniqueRecords context rows certificate)))).map (·.map Prod.fst)).flatten := by
    rw [← List.map_flatten, Ranked.flatten_windowLists, Query.results,
      arrangeTies_eq]
    rw [Ranked.rankLists_eq, Ranked.arrangeGroups_eq]
    cases query.limit <;> simp only [slice_none, slice_some] <;> rfl
  rw [lists]
  have arranged := Ranked.arrange_map_ofList ((Ranked.windowLists query.offset query.limit
    (Ranked.arrangeGroups certificate.ties (Ranked.rankLists query.recordOrder
      (query.uniqueRecords context rows certificate)))).map (·.map Prod.fst))
  rw [List.map_map] at arranged
  exact arranged

/-- The permitted rankings of one block on a bag of source rows. Bind the window parameters,
then apply {name}`Query.blockMeaning` to the bound query. If the window cannot bind, the block
permits no result. For example, an invalid bound on a noncompound query gives a mismatch. -/
def Query.meaningOn (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Ranked (List Value)) :=
  fun result => ∃ bound, query.bindWindow context.parameters = some bound ∧
    bound.blockMeaning context rows result

/-- For each context, query that is not compound, source rows and certificate, valid or not: the
rows of the run ({name}`Query.run`) are an arrangement of its ranked result
({name}`Query.rankedRun`).
Proof sketch: with a bound window, {name}`Query.rankedResults_arrange` of the bound query; with a
mismatch, both are empty. -/
theorem Query.rankedRun_arrange (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) (simple : query.compound = none) :
    (query.rankedRun context rows certificate).arrange
      (query.run context rows certificate).rows := by
  unfold Query.rankedRun Query.run
  rw [simple]
  cases query.bindWindow context.parameters with
  | none => exact (Ranked.arrange_nil_apply _).mpr rfl
  | some bound => exact bound.rankedResults_arrange context rows certificate

/-- For each list of values, query and query {lit}`bound` that {name}`Query.bindWindow` gives for
it, context, source rows and certificate: the certificate is valid for {lit}`bound` exactly when
it is valid for the query. Validity does not read the window.
Proof sketch: {lit}`bound` is the query with other window fields ({name}`Query.bindWindow_some`),
and each part of {name}`BlockCertificate.Valid` reads only the other fields. -/
theorem BlockCertificate.valid_bound {parameters : List Value} {query bound : Query}
    (found : query.bindWindow parameters = some bound) (context : EvalContext)
    (rows : List (List Value)) (certificate : BlockCertificate) :
    certificate.Valid context bound rows ↔ certificate.Valid context query rows := by
  obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
  exact Iff.rfl

/-- For each list of values, query that is not compound and query {lit}`bound` that
{name}`Query.bindWindow` gives for it: {lit}`bound` is not compound. Proof sketch:
{name}`Query.bindWindow_some`. -/
theorem Query.bound_simple {parameters : List Value} {query bound : Query}
    (found : query.bindWindow parameters = some bound) (simple : query.compound = none) :
    bound.compound = none := by
  obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
  exact simple

/-- Soundness over source rows: for each context, query that is not compound, list of source rows
and certificate such that
- the window of the query binds to the values of the context ({name}`Query.bindWindow`), and
- the certificate is valid for the rows ({name}`BlockCertificate.Valid`):

the meaning of the bag of the rows permits the ranked result of the run with the certificate
({name}`Query.rankedRun`). The fault and the overflow of the run are not premises.
Proof sketch: binding preserves validity. The bound block permits the ranking of every valid
certificate by {name}`Query.blockMeaning_of_valid`. -/
theorem Query.meaningOn_rankedRun {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate} (simple : query.compound = none)
    (binds : (query.bindWindow context.parameters).isSome = true)
    (valid : certificate.Valid context query rows) :
    query.meaningOn context (Bag.ofList rows) (query.rankedRun context rows certificate) := by
  obtain ⟨bound, found⟩ := Option.isSome_iff_exists.mp binds
  refine ⟨_, found, ?_⟩
  rw [Query.rankedRun, found, Option.map_some, Option.getD_some]
  exact Query.blockMeaning_of_valid (Query.bound_simple found simple)
    ((BlockCertificate.valid_bound found context rows certificate).mpr valid)

/-- Completeness over source rows: for each context, query that is not compound, list of source
rows and ranked result that the meaning of the bag of the rows permits: some certificate that is
valid for the rows has a run with exactly this ranked result. Failures are not excluded here.
Proof sketch: recover a certificate for the bound query by
{name}`Query.exists_certificate_of_blockMeaning`. Binding preserves its validity. -/
theorem Query.exists_certificate_of_meaningOn {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none) {result : Ranked (List Value)}
    (permitted : query.meaningOn context (Bag.ofList rows) result) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      query.rankedRun context rows certificate = result := by
  obtain ⟨bound, found, permittedBound⟩ := permitted
  obtain ⟨certificate, valid, same⟩ :=
    Query.exists_certificate_of_blockMeaning (Query.bound_simple found simple) permittedBound
  exact ⟨certificate, (BlockCertificate.valid_bound found context rows certificate).mp valid,
    by simpa [Query.rankedRun, found] using same⟩

/-- The sample over source rows: for each context, query that is not compound and list of source
rows such that the window of the query binds to the values of the context: the meaning of the bag
of the rows permits a ranked result of which the rows of the run with the default certificate
are an arrangement. The sample is a permitted result, not a claim that SQLite gives it.
Proof sketch: the default certificate is valid ({name}`BlockCertificate.valid_default`), so
soundness gives its ranked result, and {name}`Query.rankedRun_arrange`. -/
theorem Query.sample_on {context : EvalContext} {query : Query} {rows : List (List Value)}
    (simple : query.compound = none)
    (binds : (query.bindWindow context.parameters).isSome = true) :
    ∃ result, query.meaningOn context (Bag.ofList rows) result ∧
      result.arrange (query.run context rows {}).rows :=
  ⟨_, Query.meaningOn_rankedRun simple binds (BlockCertificate.valid_default context query rows),
    query.rankedRun_arrange context rows {} simple⟩

/-- For each context, query that is not compound and source rows: when the run with a certificate
has no mismatch, the window of the query binds. Proof sketch: a mismatch is exactly the case
without a bound window in {name}`Query.run`. -/
theorem Query.binds_of_run (context : EvalContext) {query : Query} (rows : List (List Value))
    (certificate : BlockCertificate) (simple : query.compound = none)
    (matched : (query.run context rows certificate).mismatch = false) :
    (query.bindWindow context.parameters).isSome = true := by
  unfold Query.run at matched
  rw [simple] at matched
  cases e : query.bindWindow context.parameters with
  | none => simp [e] at matched
  | some _ => rfl

end Belay.Sqlite.Model.Resolved
