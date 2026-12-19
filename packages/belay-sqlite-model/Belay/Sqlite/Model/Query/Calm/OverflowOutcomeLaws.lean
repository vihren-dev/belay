module

import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.SumCertain
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.RunningSumExitLaws
import all Belay.Sqlite.Model.Query.Eval.SumOrderTestLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.KeyedEntriesLaws
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Calm.SumCertain
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.RunningSumExitLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid

public section

set_option doc.verso true

/-! The overflow of an aggregate query over each valid certificate (ADR 0035, D6): the exact test
of each {lit}`SUM` call over each group ({lit}`Aggregate.overflowExit`) gives the answer of
{lit}`Query.overflowOutcome`. The answer {lean}`some true` shows that the overflow test of the
query ({lit}`Query.fails`) is true for each certificate whose arrangements are permutations of
their groups, and {lean}`some false` that it is false for each such certificate. The run of the
query reads this test only when its window binds. The answer {lean}`(none : Option Bool)` gives no
conclusion: the overflow depends on the certificate, or the test does not decide it, for example
for a {lit}`SUM` input whose integer weight is out of range. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether each arrangement of the calls of a certificate is a permutation of its group: for
each group and each call or result column position, the arrangement of the choice
({name}`CallChoice.arrange`) is a permutation of the group. -/
def BlockCertificate.ArrangesGroups (certificate : BlockCertificate) : Prop :=
  ∀ group : List (List Value),
    (∀ call, (((certificate.group group).call call).arrange group).Perm group) ∧
      ∀ index, (((certificate.group group).columnCall index).arrange group).Perm group

/-- For each context, query, source rows and certificate that is valid for them
({name}`BlockCertificate.Valid`): each arrangement of the calls of the certificate is a
permutation of its group ({name}`BlockCertificate.ArrangesGroups`).
Proof sketch: a group without an entry and a call without an entry take the default choice, which
keeps the group; an entry of a valid certificate is valid, so its arrangement is a permutation. -/
theorem BlockCertificate.arrangesGroups_of_valid {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate}
    (valid : certificate.Valid context query rows) : certificate.ArrangesGroups := by
  intro group
  unfold BlockCertificate.group
  cases found : certificate.groups.lookup group with
  | none => exact ⟨fun _ => List.Perm.refl _, fun _ => List.Perm.refl _⟩
  | some choice =>
    have entry := (valid.1 _ (mem_of_lookup_eq_some found)).2.2.2
    refine ⟨fun call => ?_, fun index => ?_⟩
    · show ((choice.calls.lookup call).getD {} |>.arrange group).Perm group
      cases e : choice.calls.lookup call with
      | none => exact List.Perm.refl _
      | some callChoice =>
        exact CallChoice.arrange_perm ((CallChoice.valid_iff _ _ _ _).mpr
          (entry.1 _ (mem_of_lookup_eq_some e)).2)
    · show ((choice.columns.lookup index).getD {} |>.arrange group).Perm group
      cases e : choice.columns.lookup index with
      | none => exact List.Perm.refl _
      | some callChoice =>
        obtain ⟨_, _, callValid⟩ := entry.2.1 _ (mem_of_lookup_eq_some e)
        exact CallChoice.arrange_perm ((CallChoice.valid_iff _ _ _ _).mpr callValid)

/-- For each context, group, choice and call: the call fails over the group with the choice
exactly when it fails over the arrangement of the choice with the default choice. Proof sketch:
for each constructor of {name}`Aggregate`, {name}`Aggregate.fails` reads the group only through
the arrangement of the choice, so both sides reduce to the same term. -/
theorem Aggregate.fails_arrange (context : EvalContext) (group : List (List Value))
    (choice : CallChoice) (call : Aggregate) :
    call.fails context group choice = call.fails context (choice.arrange group) := by
  cases call <;> rfl

/-- For each context, group, call and case {lit}`outcome`: if {name}`Aggregate.overflowExit`
gives {lit}`outcome`, then {lit}`outcome` describes the arrangements of the group for the
property "the call fails over this arrangement" ({name}`Aggregate.fails`). Proof sketch: for
{lit}`SUM`, {name}`Aggregate.sum_fails_describes`; each other call never fails. -/
theorem Aggregate.overflowExit_describes (context : EvalContext) (group : List (List Value))
    (call : Aggregate) (outcome : RangeExit)
    (test : call.overflowExit context group = some outcome) :
    outcome.Describes (fun arranged => call.fails context arranged = true) group := by
  cases call
  case sum operand => exact Aggregate.sum_fails_describes context operand group outcome test
  all_goals
    simp only [Aggregate.overflowExit, Option.some.injEq] at test
    subst test
    intro _ _ fails
    simp [Aggregate.fails] at fails

/-- For each context, group, call, choice whose arrangement is a permutation of the group, and case
{lit}`outcome` of {name}`Aggregate.overflowExit`: the call fails over the group with the choice
when the case is {name}`RangeExit.always`, and does not fail when it is {name}`RangeExit.never`.
When the case is {name}`RangeExit.sometimes` or the test gives no case, the theorem says nothing
about the call with the choice.
Proof sketch: by {name}`Aggregate.fails_arrange`, the call with the choice fails exactly when the
call with the default choice fails over the arrangement. The arrangement is a permutation of the
group, so {name}`Aggregate.overflowExit_describes` applies to it: the case {lit}`always` says that
the call fails over each permutation, and the case {lit}`never` that it fails over none. -/
theorem Aggregate.fails_of_exit {context : EvalContext} {group : List (List Value)}
    {call : Aggregate} {choice : CallChoice} (perm : (choice.arrange group).Perm group) :
    (call.overflowExit context group = some .always → call.fails context group choice = true) ∧
      (call.overflowExit context group = some .never → call.fails context group choice = false) :=
  ⟨fun test => (Aggregate.fails_arrange context group choice call).trans
      (Aggregate.overflowExit_describes context group call .always test _ perm),
    fun test => by
      rw [Aggregate.fails_arrange, Bool.eq_false_iff]
      exact Aggregate.overflowExit_describes context group call .never test _ perm⟩

/-- For each context, query, source rows and value {lit}`b`, if {name}`Query.overflowOutcome`
gives {lit}`b`: for each certificate whose arrangements are permutations of their groups
({name}`BlockCertificate.ArrangesGroups`), the query fails ({name}`Query.fails`) exactly when
{lit}`b` is true.
Proof sketch: an exit {name}`RangeExit.always` of a call over a group makes the arrangement of
the certificate fail; when each exit is {name}`RangeExit.never`, no arrangement fails. -/
theorem Query.fails_of_overflowOutcome {context : EvalContext} {query : Query}
    {rows : List (List Value)} {b : Bool} (outcome : query.overflowOutcome context rows = some b)
    {certificate : BlockCertificate} (arranges : certificate.ArrangesGroups) :
    query.fails context rows certificate = b := by
  unfold Query.overflowOutcome at outcome
  unfold Query.fails
  split at outcome
  · rename_i gate
    rw [gate, Bool.true_and]
    simp only at outcome
    split at outcome
    · rename_i always
      cases outcome
      obtain ⟨group, member, exit⟩ := List.mem_flatMap.mp (List.mem_of_elem_eq_true always)
      refine List.any_eq_true.mpr ⟨group, member, ?_⟩
      rw [Bool.or_eq_true]
      rcases List.mem_append.mp exit with exit | exit
      · obtain ⟨call, called, test⟩ := List.mem_map.mp exit
        exact Or.inl (List.any_eq_true.mpr
          ⟨call, called, (Aggregate.fails_of_exit ((arranges group).1 call)).1 test⟩)
      · obtain ⟨column, inColumns, test⟩ := List.mem_filterMap.mp exit
        cases column with
        | scalar _ => cases test
        | aggregate call =>
          simp only [Option.some.injEq] at test
          obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp inColumns
          exact Or.inr (List.any_eq_true.mpr ⟨(.aggregate call, index),
            List.mem_zipIdx_iff_getElem?.mpr found,
            (Aggregate.fails_of_exit ((arranges group).2 index)).1 test⟩)
    · split at outcome
      · rename_i never
        cases outcome
        rw [Bool.eq_false_iff]
        intro fails
        obtain ⟨group, member, fails⟩ := List.any_eq_true.mp fails
        have never : ∀ exit ∈ query.overflowExits context group, exit = some .never :=
          fun exit e => beq_iff_eq.mp
            (List.all_eq_true.mp never exit (List.mem_flatMap.mpr ⟨group, member, e⟩))
        simp only [Bool.or_eq_true, List.any_eq_true] at fails
        rcases fails with ⟨call, called, fails⟩ | ⟨⟨column, index⟩, inZip, fails⟩
        · rw [(Aggregate.fails_of_exit ((arranges group).1 call)).2
            (never _ (List.mem_append_left _ (List.mem_map_of_mem called)))] at fails
          cases fails
        · cases column with
          | scalar _ => cases fails
          | aggregate call =>
            change Aggregate.fails context group _ call = true at fails
            rw [(Aggregate.fails_of_exit ((arranges group).2 index)).2
              (never _ (List.mem_append_right _ (List.mem_filterMap.mpr
                ⟨.aggregate call, List.fst_mem_of_mem_zipIdx inZip, rfl⟩)))] at fails
            cases fails
      · cases outcome
  · rename_i gate
    cases outcome
    simp [Bool.not_eq_true] at gate ⊢
    exact fun aggregate limited => absurd (gate aggregate) limited

end Belay.Sqlite.Model.Resolved
