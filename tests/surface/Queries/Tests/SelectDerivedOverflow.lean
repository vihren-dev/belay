import Belay

set_option doc.verso true
namespace Belay.Sqlite.Model
open Resolved

/-- If every arrangement of the inputs of a sum succeeds, its overflow test gives
{name}`RangeExit.never`. An out-of-range integer can be put first. -/
theorem sumOrderTest_of_all_succeed {α : Type} (input : α → Value) (rows : List α)
    (safe : ∀ arranged : List α, arranged.Perm rows →
      (sumOf (arranged.map input)).sumValue.isNone = false) :
    sumOrderTest (rows.map input) = some .never := by
  classical
  by_cases decided : (sumOrderTest (rows.map input)).isSome
  · apply (sumOrderTest_eq_some_iff input rows decided .never).mpr
    exact fun arranged perm => by simp [safe arranged perm]
  unfold sumOrderTest at decided
  split at decided
  · rename_i classes
    split at decided
    · simp at decided
    rename_i large
    simp only [List.all_eq_true, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂] at large
    obtain ⟨row, counter⟩ := Classical.not_forall.mp large
    obtain ⟨member, bad⟩ := Classical.not_imp.mp counter
    have perm := List.perm_cons_erase member
    have ok := safe _ perm.symm
    have ints : ∀ v ∈ (row :: rows.erase row).map input, v.sumIntegerClass = true := by
      rw [← List.all_eq_true, (perm.symm.map input).all_eq]
      exact classes
    have failed : (sumOf ((row :: rows.erase row).map input)).sumValue.isNone = true := by
      apply (sumFold_fails_iff _ ints {} rfl (by decide)).mpr
      intro stays
      apply bad
      apply (fitsInt64Range_iff _).mpr
      simpa using stays 1
    simp_all
  · simp at decided

/-- If every valid block certificate avoids overflow, the test finds no overflow.
For each aggregate call, choose its input permutation in a certificate of that group. -/
theorem Resolved.Query.overflowOutcome_of_success {ctx : EvalContext} {q : Query}
    (simple : q.compound = none) (rows : List (List Value))
    (safe : ∀ c : BlockCertificate, c.distinct = none → c.ties = [] →
      c.valid ctx q rows = true → q.fails ctx rows c = false) :
    q.overflowOutcome ctx rows = some false := by
  unfold Query.overflowOutcome
  split
  · rename_i active
    have agg := (Bool.and_eq_true_iff.mp active).1
    let groups := queryGroups ctx q (filtered ctx q rows)
    have exits (g : List (List Value)) (ing : g ∈ groups) (call : Aggregate)
        (inQuery : call ∈ q.aggregates ∨ ∃ i : Nat, q.columns[i]? = some (.aggregate call)) :
        call.overflowExit ctx g = some .never := by
      cases call <;> try rfl
      rename_i e
      apply sumOrderTest_of_all_succeed
      intro arranged perm
      let call := Aggregate.sum e
      let choice : CallChoice := {rows := some arranged}
      have validChoice : choice.valid ctx g call = true := by
        simp [choice, CallChoice.valid, List.isPerm_iff.mpr perm]
      have atGroup (gc : GroupCertificate) (valid : gc.valid ctx q g)
          (fails : call.fails ctx g choice = true →
            (q.aggregates.any fun a => a.fails ctx g (gc.call a)) ||
              (q.columns.zipIdx.any fun
                | (.aggregate a, i) => a.fails ctx g (gc.columnCall i)
                | (.scalar _, _) => false)) :
          (sumOf (arranged.map (e.eval ctx))).sumValue.isNone = false := by
        let c : BlockCertificate := {groups := [(g, gc)]}
        have checked : c.valid ctx q rows = true := by
          simp [c, BlockCertificate.valid, agg, simple, groups, ‹g ∈ groups›, valid] at *
        have stop := safe c rfl rfl checked
        apply Bool.eq_false_iff.mpr
        intro bad
        have h := fails bad
        have read : c.group g = gc := by simp [c, BlockCertificate.group]
        have witness : q.fails ctx rows c = true := by
          unfold Query.fails
          rw [active, Bool.true_and]
          apply List.any_eq_true.mpr
          refine ⟨g, ing, ?_⟩
          rw [read, Bool.or_eq_true]
          rw [Bool.or_eq_true] at h
          rcases h with left | right
          · exact Or.inl left
          · obtain ⟨⟨col, i⟩, mem, val⟩ := List.any_eq_true.mp right
            right
            apply List.any_eq_true.mpr ⟨(col, i), mem, ?_⟩
            cases col <;> exact val
        simp_all
      rcases inQuery with listed | ⟨i, col⟩
      · apply atGroup {calls := [(call, choice)]}
        · simp [GroupCertificate.valid, call, validChoice, listed] at *
        · intro bad
          rw [Bool.or_eq_true]; left
          apply List.any_eq_true.mpr
          exact ⟨call, listed, by simpa [GroupCertificate.call] using bad⟩
      · apply atGroup {columns := [(i, choice)]}
        · simp [GroupCertificate.valid, Query.aggregateColumnAt, col, validChoice, call] at *
        · intro bad
          rw [Bool.or_eq_true]; right
          apply List.any_eq_true.mpr
          exact ⟨(.aggregate call, i), List.mem_zipIdx_iff_getElem?.mpr col,
            by simpa [GroupCertificate.columnCall] using bad⟩
    have allNever : ∀ x ∈ groups.flatMap (q.overflowExits ctx), x = some RangeExit.never := by
      intro x member
      obtain ⟨g, ing, member⟩ := List.mem_flatMap.mp member
      rcases List.mem_append.mp member with m | m
      · obtain ⟨a, ina, rfl⟩ := List.mem_map.mp m
        exact exits g ing a (Or.inl ina)
      · obtain ⟨col, inc, h⟩ := List.mem_filterMap.mp m
        cases col with
        | scalar _ => cases h
        | aggregate a =>
          cases h
          exact exits g ing a (Or.inr (List.mem_iff_getElem?.mp inc))
    have noAlways : some RangeExit.always ∉ groups.flatMap (q.overflowExits ctx) :=
      fun h => by cases allNever _ h
    simp [← show groups = queryGroups ctx q (filtered ctx q rows) from rfl, noAlways,
      List.all_eq_true.mpr (fun x m => beq_iff_eq.mpr (allNever x m))]
  · rfl

/-- When all valid runs of a noncompound block on fixed rows succeed, block readiness
classifies the ending as successful. The default run excludes source and expression faults.
The other valid runs exclude every overflowing arrangement of each sum. -/
theorem Resolved.Query.readiness_of_all_done {ctx : EvalContext} {q : Query}
    (simple : q.compound = none) (src : SourceRows)
    (success : ∀ c : BlockCertificate, c.valid ctx q src.rows = true →
      (q.run ctx src.rows c).blockEnding q src = .done) :
    q.readinessOn ctx src = .noneFails := by
  obtain sample := success {} (by simp [BlockCertificate.valid])
  cases hb : q.bindWindow ctx.parameters with
  | none => simp [Query.run, simple, hb, QueryRun.blockEnding] at sample
  | some bound =>
    obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ _ _ hb
    let b := { q with limit, offset, limitParameter := none, offsetParameter := none }
    have safe (c : BlockCertificate) (distinct : c.distinct = none) (ties : c.ties = [])
        (valid : c.valid ctx b src.rows = true) :
        b.fails ctx src.rows c = false := by
      have original : c.valid ctx q src.rows = true := by
        simpa only [BlockCertificate.valid, distinct, ties, GroupCertificate.valid,
          Query.aggregateColumnAt, Query.scalarColumnAt, Query.expressionTermAt,
          queryGroups, filtered, b, Option.all_none, List.all_nil, Bool.and_true] using valid
      have h := success c original
      change q.bindWindow _ = some b at hb
      by_cases fail : b.fails ctx src.rows c <;>
        simp_all [Query.run, QueryRun.blockEnding]
    have never := b.overflowOutcome_of_success simple src.rows safe
    have defaultOk := safe {} rfl rfl (by simp [BlockCertificate.valid])
    change q.bindWindow _ = some b at hb
    simp only [Query.run, simple, hb, QueryRun.blockEnding, defaultOk, Bool.false_eq_true,
      ↓reduceIte] at sample
    unfold Query.readinessOn Query.readinessWith Query.overflowOn
    simp only [Query.run, simple, hb, never, defaultOk]
    cases hs : src.fault <;> cases hm : b.mustFail ctx src.rows <;>
      cases hp : b.mayFail ctx src.rows <;> simp_all [Fault.join]
end Belay.Sqlite.Model
