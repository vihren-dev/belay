import Belay.Sqlite.Model.Queries.Steps.BlockCheck

set_option doc.verso true

/-!
# The Level 1 check for one query block over a database

{lit}`Query.check` decides for a query block over a database whether a certificate shows a ranked
result (ADR 0035, D7): the certificate is valid ({lit}`BlockCertificate.ValidIn`), it does not fail
({lit}`Query.certificateFails`), and the canonical form of its ranked result is the canonical form
of the given result. When the check is true, the result is permitted ({lit}`Query.check_sound`).
When no valid certificate with that result fails, each permitted result has a certificate that
passes ({lit}`Query.check_complete`). As over source rows, the check is {lit}`Step.checkWith` on a
step without a law, and the laws come from {lit}`Query.sound` and {lit}`Query.complete`.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- Whether a certificate is valid for a query over a database ({name}`BlockCertificate.ValidIn`):
valid for the source rows that {name}`Query.source` gives, or true without source rows. -/
def BlockCertificate.validIn (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) : Bool :=
  (query.source context database initial).all (certificate.valid context query ·.rows)

/-- For each context, query, database, initial database and certificate:
{name}`BlockCertificate.validIn` is true exactly when {name}`BlockCertificate.ValidIn` holds.
Proof sketch: the check of an optional value is the statement over its member, with
{name}`BlockCertificate.valid_iff`. -/
theorem BlockCertificate.validIn_iff (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) :
    certificate.validIn context query database initial = true ↔
      certificate.ValidIn context query database initial := by
  simp [BlockCertificate.validIn, BlockCertificate.ValidIn, Option.all_eq_true,
    BlockCertificate.valid_iff]

/-- The step of the check over a database: its input is the database, its choice is a block
certificate, valid as {name}`BlockCertificate.validIn` decides, and its run is whether the
certificate fails ({name}`Query.certificateFails`) with its ranked result
({name}`Query.rankedRunIn`). Its meaning is {name}`Query.meaning`. The step has no law. -/
def Query.checkStep (context : EvalContext) (query : Query) (initial : Option Database) :
    Step Database BlockCertificate (Bool × Ranked (List Value)) Database (Ranked (List Value)) where
  form database := database
  shown := Prod.snd
  meaning database := query.meaning context database initial
  valid database certificate := certificate.validIn context query database initial
  default _ := {}
  stepWith database certificate := (query.certificateFails context database initial certificate,
    query.rankedRunIn context database initial certificate)

/-- The Level 1 check (ADR 0035, D7) of a query over a database ({name}`Step.checkWith` of
{name}`Query.checkStep`): the certificate is valid, it does not fail, and its ranked result has the
canonical form of {lit}`result`. Use {lean}`(none : Option Database)` for {lit}`initial` outside a
two-state observation. -/
def Query.check (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) (result : Ranked (List Value)) :
    Bool :=
  (query.checkStep context initial).checkWith Prod.fst sameCanon database certificate result

/-- For each context, query, database, initial database, certificate and ranked result: the check
is true exactly when
- the certificate is valid ({name}`BlockCertificate.ValidIn`),
- it does not fail ({name}`Query.certificateFails`), and
- the canonical form of its ranked result is the canonical form of {lit}`result`.

Proof sketch: by definition, with {name}`BlockCertificate.validIn_iff` and {name}`sameCanon_iff`. -/
theorem Query.check_iff (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) (result : Ranked (List Value)) :
    query.check context database initial certificate result = true ↔
      certificate.ValidIn context query database initial ∧
        query.certificateFails context database initial certificate = false ∧
        (query.rankedRunIn context database initial certificate).canon = result.canon := by
  simp only [Query.check, Step.checkWith, Query.checkStep, Bool.and_eq_true, Bool.not_eq_true',
    BlockCertificate.validIn_iff, sameCanon_iff, and_assoc]

/-- Soundness of the Level 1 check: for each context, query that is not compound and has no derived
source, database, initial database, certificate and ranked result {lit}`result` on which the check
is true: {lit}`result` is permitted, that is, the meaning of the query permits a ranked result
whose canonical form is the canonical form of {lit}`result`.
Proof sketch: {name}`Query.sound` permits the ranked result of the certificate. -/
theorem Query.check_sound {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} {certificate : BlockCertificate} {result : Ranked (List Value)}
    (simple : query.compound = none) (plain : query.sources.all (!·.source.isSubquery) = true)
    (check : query.check context database initial certificate result = true) :
    ∃ permitted, query.meaning context database initial permitted ∧
      permitted.canon = result.canon := by
  obtain ⟨valid, notFails, same⟩ := (Query.check_iff ..).mp check
  exact ⟨_, Query.sound simple plain certificate valid notFails, same⟩

/-- Completeness of the Level 1 check: for each context, query that is not compound and has no
derived source, database, initial database and ranked result such that
- the meaning of the query permits the result, and
- no valid certificate whose ranked result ({name}`Query.rankedRunIn`) is equal to the result
  fails:

some certificate passes the check of the result.
Proof sketch: {name}`Query.complete` gives the certificate and its three properties. -/
theorem Query.check_complete {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} {result : Ranked (List Value)} (simple : query.compound = none)
    (plain : query.sources.all (!·.source.isSubquery) = true)
    (permitted : query.meaning context database initial result)
    (noFailure : ∀ certificate, certificate.ValidIn context query database initial →
      query.rankedRunIn context database initial certificate = result →
      query.certificateFails context database initial certificate = false) :
    ∃ certificate, query.check context database initial certificate result = true := by
  obtain ⟨certificate, valid, notFails, same⟩ :=
    Query.complete simple plain result permitted noFailure
  exact ⟨certificate, (Query.check_iff ..).mpr ⟨valid, notFails, same⟩⟩

/-- For each context, query that is not compound and has no derived source, database, initial
database, ranked result {lit}`result`, limit, list of candidate certificates and certificate
{lit}`c`: if the bounded search with the Level 1 check ({name}`Step.searchWith` of
{name}`Query.checkStep`) finds {lit}`c`, then {lit}`result` is permitted: the meaning of the query
permits a ranked result whose canonical form is the canonical form of {lit}`result`. The theorem
holds for each list of candidates, so also for the proposals of each finder, with errors or not.
Proof sketch: the found certificate passes the check ({name}`search_found`), and
{name}`Query.check_sound`. -/
theorem Query.searchWith_found {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} {result : Ranked (List Value)} {limit : Nat}
    {candidates : List BlockCertificate} {c : BlockCertificate} (simple : query.compound = none)
    (plain : query.sources.all (!·.source.isSubquery) = true)
    (found : (query.checkStep context initial).searchWith Prod.fst sameCanon database result limit
      candidates = .found c) :
    ∃ permitted, query.meaning context database initial permitted ∧
      permitted.canon = result.canon :=
  Query.check_sound simple plain (search_found _ limit candidates found).2

end Belay.Sqlite.Model.Resolved
