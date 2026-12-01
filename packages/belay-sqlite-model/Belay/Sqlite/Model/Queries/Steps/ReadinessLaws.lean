import Belay.Sqlite.Model.Queries.Steps.OverflowOutcome

set_option doc.verso true

/-! The laws of the readiness check (ADR 0035, D6): what each answer of
{lit}`Query.readinessOn` says about the run of the query with each certificate whose arrangements
are permutations of their groups. Other proofs use them to show that the default certificate
does not fail, or that each certificate fails with the same error. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each context, query, source rows and certificate: the fault and the mismatch of the run
with the certificate ({name}`Query.run`) are those of the run with the default certificate.
Proof sketch: no branch of {name}`Query.run` reads the certificate for the fault or the
mismatch. -/
theorem Query.run_fault_mismatch (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) :
    (query.run context rows certificate).fault = (query.run context rows).fault ∧
      (query.run context rows certificate).mismatch = (query.run context rows).mismatch := by
  unfold Query.run
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- For each context, query, source rows and value {lit}`b`, if {name}`Query.overflowOn` gives
{lit}`b`: for each certificate whose arrangements are permutations of their groups
({name}`BlockCertificate.ArrangesGroups`), the run with the certificate overflows exactly when
{lit}`b` is true.
Proof sketch: the overflow of a compound query reads no certificate; a window that does not bind
gives no overflow; else {name}`Query.fails_of_overflowOutcome` on the bound query. -/
theorem Query.overflow_of_overflowOn {context : EvalContext} {query : Query}
    {rows : List (List Value)} {b : Bool} (outcome : query.overflowOn context rows = some b)
    {certificate : BlockCertificate} (arranges : certificate.ArrangesGroups) :
    (query.run context rows certificate).overflow = b := by
  unfold Query.overflowOn at outcome
  unfold Query.run
  split
  · rename_i compound found
    rw [found] at outcome
    cases outcome
    unfold Query.run
    rw [found]
    rfl
  · rename_i found
    rw [found] at outcome
    simp only at outcome
    split
    · rename_i bound
      rw [bound] at outcome
      cases outcome
      rfl
    · rename_i _ bound
      rw [bound] at outcome
      exact Query.fails_of_overflowOutcome outcome arranges

/-- For each run with an error ({name}`QueryRun.error`): the run has a fault that is not
{lean}`Fault.none`, an overflow or a mismatch. Proof sketch: each branch of
{name}`QueryRun.error` that gives an error reads one of the three flags. -/
theorem QueryRun.fails_of_error {run : QueryRun} {error : ExecutionError}
    (failed : run.error = some error) :
    (run.fault != .none || run.overflow || run.mismatch) = true := by
  unfold QueryRun.error at failed
  cases m : run.mismatch <;> cases o : run.overflow <;> cases f : run.fault <;>
    simp_all

/-- For each context, query and source rows on which {name}`Query.readinessOn` gives
{name}`Readiness.noneFails`, and each certificate whose arrangements are permutations of their
groups ({name}`BlockCertificate.ArrangesGroups`):
- the fault of the source rows is {lean}`Fault.none`;
- the fault of the run with the certificate is {lean}`Fault.none`;
- the run does not overflow;
- the run is not a mismatch.

Proof sketch: the fault and the mismatch do not depend on the certificate
({name}`Query.run_fault_mismatch`), so the checks of the readiness branches on the default run
apply to the run with the certificate. The answer {lit}`noneFails` comes only from the branch in
which the source and the run have no fault, there is no mismatch and the overflow test gives
{lean}`some false`; {name}`Query.overflow_of_overflowOn` then gives no overflow for the
certificate. -/
theorem Query.readinessOn_noneFails {context : EvalContext} {query : Query}
    {source : SourceRows} (ready : query.readinessOn context source = .noneFails)
    {certificate : BlockCertificate} (arranges : certificate.ArrangesGroups) :
    source.fault = .none ∧ (query.run context source.rows certificate).fault = .none ∧
      (query.run context source.rows certificate).overflow = false ∧
      (query.run context source.rows certificate).mismatch = false := by
  obtain ⟨sameFault, sameMismatch⟩ := Query.run_fault_mismatch context query source.rows certificate
  rw [sameFault, sameMismatch]
  unfold Query.readinessOn Query.readinessWith at ready
  split at ready
  · cases ready
  · rename_i clean
    split at ready
    · cases ready
    · rename_i matched
      split at ready
      · cases ready
      · rename_i bounded
        rw [Query.overflow_of_overflowOn bounded arranges]
        split at ready
        · cases ready
        · rename_i notMust
          cases f : (query.run context source.rows).fault <;> simp_all
      · cases ready

/-- For each context, query and source rows on which {name}`Query.readinessOn` gives
{lean}`Readiness.fails error`, and each certificate whose arrangements are permutations of their
groups ({name}`BlockCertificate.ArrangesGroups`): the error of the run with the certificate
({name}`QueryRun.error`) is {lit}`error`.

Proof sketch: as for {name}`Query.readinessOn_noneFails`, the fault and the mismatch are those of
the default run. A mismatch gives {lean}`ExecutionError.datatypeMismatch` in both. The overflow
test gives {lean}`some true` only when the run with each certificate overflows
({name}`Query.overflow_of_overflowOn`), which gives {lean}`ExecutionError.integerOverflow`; else
the fault {lean}`Fault.must` gives {lean}`ExecutionError.functionError`. -/
theorem Query.readinessOn_fails {context : EvalContext} {query : Query}
    {source : SourceRows} {error : ExecutionError}
    (ready : query.readinessOn context source = .fails error)
    {certificate : BlockCertificate} (arranges : certificate.ArrangesGroups) :
    (query.run context source.rows certificate).error = some error := by
  obtain ⟨sameFault, sameMismatch⟩ := Query.run_fault_mismatch context query source.rows certificate
  unfold QueryRun.error
  rw [sameFault, sameMismatch]
  unfold Query.readinessOn Query.readinessWith at ready
  split at ready
  · cases ready
  · split at ready
    · rename_i matched
      cases ready
      simp [matched]
    · rename_i matched
      split at ready
      · rename_i bounded
        cases ready
        simp [matched, Query.overflow_of_overflowOn bounded arranges]
      · rename_i bounded
        split at ready
        · rename_i must
          cases ready
          simp_all [Query.overflow_of_overflowOn bounded arranges]
        · cases ready
      · cases ready

/-- The law of "none fails" (ADR 0035, D6): for each context, query, database and initial
database on which the readiness check ({name}`Query.readiness`) gives
{name}`Readiness.noneFails`, no valid certificate ({name}`BlockCertificate.ValidIn`) fails
({name}`Query.certificateFails`). The law holds for each shape of query; the certificate holds
the choices of the outer block only.
Proof sketch: the check gives source rows; a valid certificate arranges each group by a
permutation ({name}`BlockCertificate.arrangesGroups_of_valid`), and
{name}`Query.readinessOn_noneFails` gives each part of the failure. -/
theorem Query.certificateFails_of_noneFails {context : EvalContext} {query : Query}
    {database : Database} {initial : Option Database}
    (ready : query.readiness context database initial = .noneFails)
    (certificate : BlockCertificate) (valid : certificate.ValidIn context query database initial) :
    query.certificateFails context database initial certificate = false := by
  unfold Query.readiness at ready
  unfold Query.certificateFails
  cases found : query.source context database initial with
  | none => rw [found] at ready; cases ready
  | some source =>
    rw [found] at ready
    obtain ⟨clean, fault, overflow, mismatch⟩ := Query.readinessOn_noneFails ready
      (BlockCertificate.arrangesGroups_of_valid (valid source found))
    simp [clean, fault, overflow, mismatch]

/-- The law of "each fails" (ADR 0035, D6): for each context, query, database, initial database
and error on which the readiness check ({name}`Query.readiness`) gives
{lean}`Readiness.fails error`, and each valid certificate ({name}`BlockCertificate.ValidIn`):
- the certificate fails ({name}`Query.certificateFails`);
- the query has source rows ({name}`Query.source`), and the error of the run with the certificate
  over them ({name}`QueryRun.error`) is {lit}`error`.
Proof sketch: as for {name}`Query.certificateFails_of_noneFails`, with
{name}`Query.readinessOn_fails`; an error implies a failure ({name}`QueryRun.fails_of_error`). -/
theorem Query.certificateFails_of_fails {context : EvalContext} {query : Query}
    {database : Database} {initial : Option Database} {error : ExecutionError}
    (ready : query.readiness context database initial = .fails error)
    (certificate : BlockCertificate) (valid : certificate.ValidIn context query database initial) :
    query.certificateFails context database initial certificate = true ∧
      ∃ source, query.source context database initial = some source ∧
        (query.run context source.rows certificate).error = some error := by
  unfold Query.readiness at ready
  unfold Query.certificateFails
  cases found : query.source context database initial with
  | none => rw [found] at ready; cases ready
  | some source =>
    rw [found] at ready
    have failed := Query.readinessOn_fails ready
      (BlockCertificate.arrangesGroups_of_valid (valid source found))
    refine ⟨?_, source, rfl, failed⟩
    have flags := QueryRun.fails_of_error failed
    simp only [Bool.or_eq_true] at flags ⊢
    rcases flags with (flag | flag) | flag
    · exact Or.inl (Or.inl (Or.inr flag))
    · exact Or.inl (Or.inr flag)
    · exact Or.inr flag

end Belay.Sqlite.Model.Resolved
