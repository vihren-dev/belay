import Belay.Sqlite.Model.Queries.Steps.BlockMeaning

set_option doc.verso true

/-!
# Sound, Complete and Sample for one query block over a database

The meaning of a query block over a database ({lit}`Query.meaning`) reads the bag form of its
sources ({lit}`QuerySource.joinBag`), so the scan order of a table is not a choice. The evaluator
reads the source rows that {lit}`Query.source` gives. A certificate *fails*
({lit}`Query.certificateFails`, ADR 0035, D1) when the evaluator gives no source rows, when the
fault of the source rows is not {lit}`Fault.none`, or when the run with the certificate has a
fault, an overflow or a mismatch. For a query block that is not compound and has no derived
source, the three theorems of D1 hold: {lit}`Query.sound`, {lit}`Query.complete` and
{lit}`Query.sample`.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The meaning of one query block over a database: the results of the block
({name}`Query.meaningOn`) on the rows of the bag form of its sources, joined in written order
from the one row without cells ({name}`QuerySource.joinBag`). No result is permitted when a
table is missing. {lit}`initial` is the database that the sources of the initial origin read; use
{lean}`(none : Option Database)` outside a two-state observation. -/
def Query.meaning (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database := none) : ND (Ranked (List Value)) :=
  fun result => ∃ source, query.sources.foldlM (QuerySource.joinBag context database initial)
    ⟨Bag.ofList [[]], 0, .none, []⟩ = some source ∧ query.meaningOn context source.rows result

/-- Whether a certificate is valid for a query over a database: valid for the source rows that
{name}`Query.source` gives ({name}`BlockCertificate.Valid`). When {name}`Query.source` gives
{lean}`(none : Option SourceRows)`, each certificate is valid. A source with zero rows gives
source rows, and the certificate must be valid for them. -/
def BlockCertificate.ValidIn (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) : Prop :=
  ∀ source ∈ query.source context database initial, certificate.Valid context query source.rows

/-- Whether a certificate fails for a query over a database: the evaluator gives no source rows
({name}`Query.source`), or the fault of the source rows is not {lean}`Fault.none`, or the run with
the certificate ({name}`Query.run`) has a fault that is not {lean}`Fault.none`, an overflow or a
mismatch. -/
def Query.certificateFails (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) : Bool :=
  match query.source context database initial with
  | none => true
  | some source =>
    let run := query.run context source.rows certificate
    source.fault != .none || run.fault != .none || run.overflow || run.mismatch

/-- The ranked result of a query over a database with a certificate: the ranked result of the run
on the source rows ({name}`Query.rankedRun`), or no group when {name}`Query.source` gives
{lean}`(none : Option SourceRows)`. Source rows with zero rows are run, so an aggregate query can
give a group there, for example the count 0. The
theorems read it only for a certificate that does not fail. -/
def Query.rankedRunIn (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) : Ranked (List Value) :=
  ((query.source context database initial).map (query.rankedRun context ·.rows certificate)).getD []

/-- For each context, query without a derived source, database, initial database and source rows
that {name}`Query.source` gives: the meaning of the query is the meaning of the block on the bag
of the source rows.
Proof sketch: the bag form of the source rows is the fold of {name}`QuerySource.joinBag`
({name}`Query.source_toBag`). -/
theorem Query.meaning_iff {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} (plain : query.sources.all (!·.source.isSubquery) = true)
    {source : SourceRows} (found : query.source context database initial = some source)
    (result : Ranked (List Value)) :
    query.meaning context database initial result ↔
      query.meaningOn context (Bag.ofList source.rows) result := by
  have bags := Query.source_toBag context query database initial plain
  rw [found, Option.map_some] at bags
  simp only [Query.meaning, ← bags, Option.some.injEq, exists_eq_left']
  rfl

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

/-- Soundness (ADR 0035, D1): for each context, query that is not compound and has no derived
source, database, initial database and certificate such that the certificate is valid
({name}`BlockCertificate.ValidIn`) and does not fail ({name}`Query.certificateFails`): the meaning
of the query permits the ranked result of its run ({name}`Query.rankedRunIn`). The proof reads
from the failure only that source rows exist and that the run has no mismatch.
Proof sketch: {name}`Query.meaningOn_rankedRun` on the source rows, and
{name}`Query.meaning_iff`. -/
theorem Query.sound {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} (simple : query.compound = none)
    (plain : query.sources.all (!·.source.isSubquery) = true) (certificate : BlockCertificate)
    (valid : certificate.ValidIn context query database initial)
    (notFails : query.certificateFails context database initial certificate = false) :
    query.meaning context database initial
      (query.rankedRunIn context database initial certificate) := by
  unfold Query.certificateFails at notFails
  cases found : query.source context database initial with
  | none => simp [found] at notFails
  | some source =>
    simp only [found, Bool.or_eq_false_iff] at notFails
    rw [Query.meaning_iff plain found, Query.rankedRunIn, found, Option.map_some, Option.getD_some]
    exact Query.meaningOn_rankedRun simple
      (Query.binds_of_run context _ certificate simple notFails.2) (valid source found)

/-- Completeness (ADR 0035, D1): for each context, query that is not compound and has no derived
source, database, initial database and ranked result such that
- the meaning permits the result, and
- no valid certificate whose ranked result ({name}`Query.rankedRunIn`) is equal to the result
  fails ({name}`Query.certificateFails`):

some valid certificate does not fail, and the canonical form of the ranked result of its run is
the canonical form of the result ({name}`Ranked.canon`). The premise of D1, that no valid
certificate fails, implies the second premise. A valid certificate with another ranked result can
fail.
Proof sketch: a permitted result needs source rows; {name}`Query.exists_certificate_of_meaningOn`
gives a valid certificate whose ranked result is equal to the result, and the premise excludes its
failure. -/
theorem Query.complete {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} (simple : query.compound = none)
    (plain : query.sources.all (!·.source.isSubquery) = true)
    (result : Ranked (List Value)) (permitted : query.meaning context database initial result)
    (noneFails : ∀ certificate, certificate.ValidIn context query database initial →
      query.rankedRunIn context database initial certificate = result →
      query.certificateFails context database initial certificate = false) :
    ∃ certificate : BlockCertificate, certificate.ValidIn context query database initial ∧
      query.certificateFails context database initial certificate = false ∧
      (query.rankedRunIn context database initial certificate).canon = result.canon := by
  obtain ⟨bag, folded, _⟩ := id permitted
  have bags := Query.source_toBag context query database initial plain
  rw [folded] at bags
  obtain ⟨source, found, -⟩ := Option.map_eq_some_iff.mp bags
  rw [Query.meaning_iff plain found] at permitted
  obtain ⟨certificate, valid, same⟩ := Query.exists_certificate_of_meaningOn simple permitted
  have validIn : certificate.ValidIn context query database initial := by
    intro other member
    cases found.symm.trans member
    exact valid
  have ranked : query.rankedRunIn context database initial certificate = result := by
    rw [Query.rankedRunIn, found, Option.map_some, Option.getD_some, same]
  exact ⟨certificate, validIn, noneFails certificate validIn ranked, by rw [ranked]⟩

/-- The sample (ADR 0035, D1): for each context, query that is not compound and has no derived
source, database and initial database on which the default certificate does not fail: the query
has source rows, and its meaning permits a ranked result of which the rows of the run with the
default certificate ({name}`Query.run`) are an arrangement. The default certificate is valid for
each query, so the premise of D1 for completeness, that no valid certificate fails, implies the
premise here.
Proof sketch: {name}`Query.sample_on` on the source rows, and {name}`Query.meaning_iff`. -/
theorem Query.sample {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} (simple : query.compound = none)
    (plain : query.sources.all (!·.source.isSubquery) = true)
    (notFails : query.certificateFails context database initial {} = false) :
    ∃ source result, query.source context database initial = some source ∧
      query.meaning context database initial result ∧
      result.arrange (query.run context source.rows {}).rows := by
  unfold Query.certificateFails at notFails
  cases found : query.source context database initial with
  | none => simp [found] at notFails
  | some source =>
    simp only [found, Bool.or_eq_false_iff] at notFails
    obtain ⟨result, permitted, arranged⟩ := Query.sample_on (rows := source.rows) simple
      (Query.binds_of_run context _ {} simple notFails.2)
    exact ⟨source, result, rfl, (Query.meaning_iff plain found result).mpr permitted, arranged⟩

end Belay.Sqlite.Model.Resolved
