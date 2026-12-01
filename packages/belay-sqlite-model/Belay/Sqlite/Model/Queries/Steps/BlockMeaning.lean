import Belay.Sqlite.Model.Queries.Steps.BlockChoice

set_option doc.verso true

/-!
# The meaning of one query block over its source rows

{lit}`Query.meaningOn context query rows` is the meaning of the block step
({lit}`Query.blockStep`) on a bag of source rows, with the window of the query bound to the
values of the context ({lit}`Query.bindWindow`), as {lit}`Query.run` binds it. When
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

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The ranked result that the evaluator gives with a certificate: the tie groups of the records
of the sort ({name}`Query.uniqueRecords`) in the stable order of {name}`Query.recordOrder`
({name}`Ranked.rankLists`), each arranged by the {lit}`ties` field
({name}`Ranked.arrangeGroups`), the window of {lit}`OFFSET` and {lit}`LIMIT` over the groups
({name}`Ranked.windowLists`), and the result row of each record, each group as a bag. Without a
choice, use {lean}`({} : BlockCertificate)`. -/
def Query.rankedResults (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : Ranked (List Value) :=
  (Ranked.windowLists query.offset query.limit (Ranked.arrangeGroups certificate.ties
    (Ranked.rankLists query.recordOrder (query.uniqueRecords context rows certificate)))).map
    fun group => Bag.ofList (group.map Prod.fst)

/-- For each context, query, source rows and certificate, valid or not, compound or not: the
result rows of the evaluator ({name}`Query.results`) are an arrangement of the ranked result
({name}`Query.rankedResults`).
Proof sketch: the arranged sort is the concatenation of the arranged tie groups
({name}`arrangeTies_eq_arrangeGroups`), the drop and the take are the slice of the concatenation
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
      arrangeTies_eq_arrangeGroups]
    cases query.limit <;> rfl
  rw [lists]
  have arranged := Ranked.arrange_map_ofList ((Ranked.windowLists query.offset query.limit
    (Ranked.arrangeGroups certificate.ties (Ranked.rankLists query.recordOrder
      (query.uniqueRecords context rows certificate)))).map (·.map Prod.fst))
  rw [List.map_map] at arranged
  exact arranged

/-- For each context, query that is not compound, source rows and certificate, valid or not: the
ranked result of the evaluator is the result that the block step shows for the choice of the
certificate ({name}`BlockCertificate.blockChoice`).
Proof sketch: the records of the sort are the DISTINCT run of the tail
({name}`Query.uniqueRecords_eq`), so both sides are the same window of the same tie groups
({name}`Step.orderTail_stepWith`, {name}`Query.blockStep_run`). -/
theorem Query.rankedResults_eq_shown (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) (simple : query.compound = none) :
    query.rankedResults context rows certificate = (query.blockStep context).shown
      ((query.blockStep context).stepWith rows (certificate.blockChoice context query rows)) := by
  rw [Query.blockStep_run]
  show _ = List.map Bag.ofList (query.orderTail.stepWith _ _)
  rw [Query.orderTail, Step.orderTail_stepWith, ← query.uniqueRecords_eq context rows certificate
    simple, List.map_map]
  rfl

/-- The meaning of one query block on a bag of source rows {lit}`rows`: the results of the block
step of the query with its window bound to the values of the context ({name}`Query.bindWindow`).
When {name}`Query.bindWindow` gives {lean}`(none : Option Query)`, no result is permitted.
For a query that is not compound, {name}`Query.run` then reports a mismatch: SQLite stops the
query with {lit}`datatype mismatch`. -/
def Query.meaningOn (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Ranked (List Value)) :=
  fun result => ∃ bound, query.bindWindow context.parameters = some bound ∧
    (bound.blockStep context).meaning rows result

/-- The ranked result of the run of a query with a certificate, as {name}`Query.run` binds the
window: the ranked result of the bound query ({name}`Query.rankedResults`), or no group for a
mismatch. -/
def Query.rankedRun (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : Ranked (List Value) :=
  ((query.bindWindow context.parameters).map (·.rankedResults context rows certificate)).getD []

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
Proof sketch: the choice of a valid certificate is valid for the block step
({name}`BlockCertificate.blockChoice_valid`), the step is lawful, and the ranked result is the
result that the step shows ({name}`Query.rankedResults_eq_shown`). -/
theorem Query.meaningOn_rankedRun {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate} (simple : query.compound = none)
    (binds : (query.bindWindow context.parameters).isSome = true)
    (valid : certificate.Valid context query rows) :
    query.meaningOn context (Bag.ofList rows) (query.rankedRun context rows certificate) := by
  obtain ⟨bound, found⟩ := Option.isSome_iff_exists.mp binds
  refine ⟨_, found, ?_⟩
  rw [Query.rankedRun, found, Option.map_some, Option.getD_some,
    Query.rankedResults_eq_shown context _ rows certificate (Query.bound_simple found simple)]
  exact (Query.blockStep_lawful ..).sound (BlockCertificate.blockChoice_valid
    ((BlockCertificate.valid_bound found context rows certificate).mpr valid))

/-- Completeness over source rows: for each context, query that is not compound, list of source
rows and ranked result that the meaning of the bag of the rows permits: some certificate that is
valid for the rows has a run with exactly this ranked result. Failures are not excluded here.
Proof sketch: the law of the block step gives a valid choice that shows the result, and
{name}`BlockCertificate.ofBlockChoice_valid` gives a valid certificate with the same run. -/
theorem Query.exists_certificate_of_meaningOn {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none) {result : Ranked (List Value)}
    (permitted : query.meaningOn context (Bag.ofList rows) result) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      query.rankedRun context rows certificate = result := by
  obtain ⟨bound, found, permittedBound⟩ := permitted
  have boundSimple := Query.bound_simple found simple
  obtain ⟨choice, validChoice, rfl⟩ := (Query.blockStep_lawful ..).complete permittedBound
  obtain ⟨valid, same⟩ := BlockCertificate.ofBlockChoice_valid context bound rows boundSimple
    choice validChoice
  refine ⟨_, (BlockCertificate.valid_bound found context rows _).mp valid, ?_⟩
  rw [Query.rankedRun, found, Option.map_some, Option.getD_some,
    Query.rankedResults_eq_shown context bound rows _ boundSimple, same]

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

end Belay.Sqlite.Model.Resolved
