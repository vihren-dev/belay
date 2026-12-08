import Belay.Sqlite.Model.Queries.Steps.OrderStepAgreement

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# Each valid choice of the tail comes from a valid certificate

The records of a block ({name}`records`) read only the {lit}`groups` field of a certificate, and
the records of the sort ({name}`Query.uniqueRecords`) read the {lit}`groups` and
{lit}`distinct` fields. So a valid choice of the tail on the records of a valid certificate gives
a valid certificate with the same groups ({lit}`BlockCertificate.withTail`): its DISTINCT
arrangement is the choice for {lit}`SELECT DISTINCT` and none otherwise, and its tie
arrangements are the entries of the choice that are a permutation of a tie group. Its tail run is
the run of the choice.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context, query, rows and certificates {lit}`c₁` and {lit}`c₂` with the same groups:
the records are the same.
Proof sketch: unfolding {name}`records` shows that it reads the certificate only through the
lookup of a group in {lit}`groups`, which the equality rewrites. -/
theorem records_groups_congr (context : EvalContext) (query : Query) (rows : List (List Value))
    {c₁ c₂ : BlockCertificate} (same : c₁.groups = c₂.groups) :
    records context query rows c₁ = records context query rows c₂ := by
  unfold records BlockCertificate.group
  rw [same]

/-- For each context, query, source rows and certificates {lit}`c₁` and {lit}`c₂` with the same
groups and the same DISTINCT arrangement: the records of the sort are the same.
Proof sketch: unfolding {name}`Query.uniqueRecords` shows the records
({name}`records_groups_congr`) and the DISTINCT field, which the equalities rewrite. -/
theorem Query.uniqueRecords_congr (context : EvalContext) (query : Query)
    (rows : List (List Value)) {c₁ c₂ : BlockCertificate} (same : c₁.groups = c₂.groups)
    (sameDistinct : c₁.distinct = c₂.distinct) :
    query.uniqueRecords context rows c₁ = query.uniqueRecords context rows c₂ := by
  unfold Query.uniqueRecords
  rw [records_groups_congr context query _ same, sameDistinct]

/-- The certificate with the groups of {lit}`certificate` and the tail choice {lit}`choice`: the
DISTINCT arrangement of the choice for {lit}`SELECT DISTINCT` and none otherwise, and the tie
arrangements of the choice that are a permutation of a tie group of the sorted records. -/
def BlockCertificate.withTail (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) (choice : Option (List Record) × List (List Record)) :
    BlockCertificate :=
  let arranged : BlockCertificate :=
    { certificate with distinct := query.distinct.bind fun _ => choice.1 }
  let groups := Ranked.rankLists query.recordOrder (query.uniqueRecords context rows arranged)
  { arranged with ties := choice.2.filter fun entry => groups.any (entry.isPerm ·) }

/-- For each context, query that is not compound, source rows, valid certificate and choice of
the tail that is valid on its records: the certificate {name}`BlockCertificate.withTail` is
valid, has the same groups, and its tail run is the run of the choice. With
{name}`Query.results_eq_orderTail`, the result rows of the evaluator with it are the rows of that
run.
Proof sketch: the records do not change ({name}`records_groups_congr`). A DISTINCT arrangement
is kept only for {lit}`SELECT DISTINCT`, where a valid choice is a permutation of the records.
A kept tie entry is a permutation of a tie group. The DISTINCT run is the same, and the entries
that are dropped arrange no group ({name}`Ranked.arrangeGroups_filter`). -/
theorem Query.exists_valid_of_orderTail_valid (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) (simple : query.compound = none)
    (valid : certificate.Valid context query rows)
    (choice : Option (List Record) × List (List Record))
    (validChoice : query.orderTail.valid
      (records context query (filtered context query rows) certificate) choice = true) :
    let completed := certificate.withTail context query rows choice
    completed.Valid context query rows ∧ completed.groups = certificate.groups ∧
      query.orderTail.stepWith (records context query (filtered context query rows) completed)
        (completed.distinct, completed.ties) =
      query.orderTail.stepWith
        (records context query (filtered context query rows) certificate) choice := by
  intro completed
  obtain ⟨d, a⟩ := choice
  have sameRecords := records_groups_congr context query (filtered context query rows)
    (c₁ := completed) (c₂ := certificate) rfl
  rw [Query.orderTail, Step.orderTail_valid_iff, Step.distinctOr_valid_iff] at validChoice
  have sameRun : (Step.distinctOr (query.distinct.map sameRecord)).stepWith
      (records context query (filtered context query rows) certificate) completed.distinct =
      (Step.distinctOr (query.distinct.map sameRecord)).stepWith
        (records context query (filtered context query rows) certificate) d := by
    rw [show completed.distinct = query.distinct.bind fun _ => d from rfl]
    cases query.distinct <;> rfl
  have unique : query.uniqueRecords context rows completed =
      (Step.distinctOr (query.distinct.map sameRecord)).stepWith
        (records context query (filtered context query rows) certificate) d := by
    rw [Query.uniqueRecords_eq context query rows completed simple, sameRecords, sameRun]
  have tieGroups : Ranked.rankLists query.recordOrder
      (query.uniqueRecords context rows
        { certificate with distinct := query.distinct.bind fun _ => d }) =
      Ranked.rankLists query.recordOrder (query.uniqueRecords context rows completed) :=
    congrArg _ (Query.uniqueRecords_congr context query rows rfl rfl)
  refine ⟨⟨valid.1, fun arranged mem => ?_, fun arranged mem => ?_⟩, rfl, ?_⟩
  · cases hd : query.distinct with
    | none => simp [completed, BlockCertificate.withTail, hd] at mem
    | some collations =>
      simp only [completed, BlockCertificate.withTail, hd, Option.bind_some] at mem
      rw [hd] at validChoice
      refine ⟨simple, ⟨collations, rfl⟩, ?_⟩
      rw [sameRecords]
      exact validChoice.resolve_left (by simp) arranged mem
  · simp only [completed, BlockCertificate.withTail, List.mem_filter, List.any_eq_true] at mem
    obtain ⟨-, g, hg, perm⟩ := mem
    rw [tieGroups] at hg
    exact ⟨g, hg, List.isPerm_iff.mp perm⟩
  · rw [Query.orderTail, Step.orderTail_stepWith, Step.orderTail_stepWith, sameRecords, sameRun]
    congr 2
    show Ranked.arrangeGroups (a.filter _) _ = _
    rw [← unique, ← tieGroups]
    refine Ranked.arrangeGroups_filter _ a _ fun x _ g hg perm => ?_
    exact List.any_eq_true.mpr ⟨g, hg, perm⟩

end Belay.Sqlite.Model.Resolved
