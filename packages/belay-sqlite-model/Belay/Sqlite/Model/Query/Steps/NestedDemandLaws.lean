module

import all Belay.Sqlite.Model.Query.Calm.ExecutionError
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Calm.ExecutionError
public import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! Failure and row agreement for the direct reader of a derived source. -/

namespace Belay.Sqlite.Model.Resolved

/-- On fixed source rows, when {name}`Query.readinessOn` answers, each certificate that
arranges its aggregate groups gives the same block ending as the sample. The fault and
mismatch are independent of the choices. Readiness fixes overflow unless mismatch already
determines the ending. -/
theorem Query.sameEnding_of_readinessOn {ctx : EvalContext} {q : Query} {src : SourceRows}
    (answered : q.readinessOn ctx src ≠ .refused) {c : BlockCertificate}
    (valid : c.ArrangesGroups) :
    (q.run ctx src.rows c).blockEnding q src = (q.run ctx src.rows).blockEnding q src := by
  obtain ⟨fault, mismatch⟩ := q.run_fault_mismatch ctx src.rows c
  simp only [QueryRun.blockEnding, fault, mismatch]
  cases h : q.overflowOn ctx src.rows with
  | some b =>
    have sample := BlockCertificate.arrangesGroups_of_valid
      (BlockCertificate.valid_default ctx q src.rows)
    rw [q.overflow_of_overflowOn h valid, q.overflow_of_overflowOn h sample]
  | none =>
    unfold readinessOn readinessWith at answered
    rw [h] at answered
    split at answered
    · contradiction
    · split at answered
      · rename_i bad
        simp_all
      · contradiction

/-- For a list of base sources, joining occurrences gives the same state as the database
reader on success, and both are unavailable on a missing lookup. Induct on the sources.
Each base source calls the original join with the same state. -/
theorem Query.joinOccurrences_plain (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (sources : List QuerySource) (seed : SourceRows)
    (plain : sources.all (!·.source.isSubquery) = true) :
    q.joinOccurrences ctx db initial sources [] seed =
      (sources.foldlM (QuerySource.join ctx db initial) seed).map Except.ok := by
  induction sources generalizing seed with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨kind, src, cond⟩ := j
    simp only [List.all_cons, Bool.and_eq_true] at plain
    have later := fun state => ih state plain.2
    cases src <;> try contradiction
    all_goals
      simp only [joinOccurrences, Bool.false_eq_true, ↓reduceIte, List.foldlM, bind, Option.bind]
      first
      | exact False.elim (Bool.noConfusion plain.1)
      | split <;> simp_all only [Option.map_none]


end Belay.Sqlite.Model.Resolved
