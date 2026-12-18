module

import all Belay.Sqlite.Model.Query.Calm.ExecutionError
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Calm.ExecutionError
public import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun

public section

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

/-- When database readiness reports success, the source exists and is faultless. Every
valid choice of the outer block runs on those rows without a fault, overflow or mismatch.
Unfold the source lookup and apply the readiness law on rows. -/
theorem Query.sourceRuns_of_noneFails {context : EvalContext} {query : Query}
    {database : Database} {initial : Option Database}
    (ready : query.readiness context database initial = .noneFails) :
    ∃ src, query.source context database initial = some src ∧ src.fault = .none ∧
      ∀ c : BlockCertificate, c.Valid context query src.rows →
        (query.run context src.rows c).fault = .none ∧
        (query.run context src.rows c).overflow = false ∧
        (query.run context src.rows c).mismatch = false := by
  unfold Query.readiness at ready
  cases h : query.source context database initial with
  | none => rw [h] at ready; cases ready
  | some src =>
    simp only [h] at ready
    have facts := fun (c : BlockCertificate) (v : c.Valid context query src.rows) =>
      Query.readinessOn_noneFails ready (BlockCertificate.arrangesGroups_of_valid v)
    exact ⟨src, rfl, (facts {} (BlockCertificate.valid_default ..)).1, fun c v => (facts c v).2⟩

/-- If database readiness reports an error, a source exists on which every valid choice of
the outer block has that error. Inspect the lookup and apply the failure law on rows. -/
theorem Query.sourceRuns_of_fails {context : EvalContext} {query : Query}
    {database : Database} {initial : Option Database} {error : ExecutionError}
    (ready : query.readiness context database initial = .fails error) :
    ∃ src, query.source context database initial = some src ∧
      ∀ c : BlockCertificate, c.Valid context query src.rows →
        (query.run context src.rows c).error = some error := by
  unfold Query.readiness at ready
  cases h : query.source context database initial with
  | none => rw [h] at ready; cases ready
  | some src =>
    simp only [h] at ready
    exact ⟨src, rfl, fun _ valid =>
      Query.readinessOn_fails ready (BlockCertificate.arrangesGroups_of_valid valid)⟩

/-- Checking an empty list of expressions for a single row never finds a failure.
Proof sketch: the inner search is empty. -/
theorem anyMayFail_nil (context : EvalContext) (row : List Value) :
    anyMayFail context [row] [] = false := by
  simp [anyMayFail]

end Belay.Sqlite.Model.Resolved
