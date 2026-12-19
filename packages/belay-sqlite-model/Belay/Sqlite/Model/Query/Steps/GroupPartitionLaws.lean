module

import Belay.Sqlite.Model.Bags.GroupByLaws
import Belay.Sqlite.Model.Expressions.ComparisonOrderLaws
import all Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Eval.GroupsPairwiseLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.SelectGroupLaws
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
public import Belay.Sqlite.Model.Query.Eval.GroupsPairwiseLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval

public section

set_option doc.verso true

/-! The evaluator groups represent the partition of the input bag. Each group has a unique key. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context, list of grouping terms and two rows: the rows are the same for the terms
({name}`sameGroup`) exactly when the values of each term in the two rows compare as equal under
the collation of the term.
Proof sketch: induction on the terms. -/
theorem sameGroup_iff (context : EvalContext) (terms : List (Expr × Collation))
    (first second : List Value) : sameGroup context terms first second = true ↔
      ∀ term ∈ terms,
        term.2.compare (term.1.eval context first) (term.1.eval context second) = .eq := by
  induction terms with
  | nil => simp [sameGroup]
  | cons term terms ih =>
    simp only [sameGroup, List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      beq_iff_eq, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

/-- For each context and list of grouping terms: the test {name}`sameGroup` is an equivalence.
Proof sketch: each collation compares as a total preorder ({lit}`Std.TransCmp`), so equality
under it is reflexive, symmetric and transitive for each term. -/
theorem sameGroup_equivalence (context : EvalContext) (terms : List (Expr × Collation)) :
    Equivalence fun first second => sameGroup context terms first second = true where
  refl _ := (sameGroup_iff ..).mpr fun _ _ => Std.ReflCmp.compare_self
  symm same := (sameGroup_iff ..).mpr fun term member =>
    Std.OrientedCmp.eq_symm ((sameGroup_iff ..).mp same term member)
  trans same₁ same₂ := (sameGroup_iff ..).mpr fun term member =>
    Std.TransCmp.eq_trans ((sameGroup_iff ..).mp same₁ term member)
      ((sameGroup_iff ..).mp same₂ term member)

/-- The groups that an aggregate query permits for a bag of rows: the one group of all rows
without {lit}`GROUP BY`, else the classes of the rows under {name}`sameGroup`. -/
def groupsMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Bag (Bag (List Value))) :=
  if query.groupBy.isEmpty then pure (Bag.ofList [rows])
  else pure (Bag.groupBy (sameGroup context query.groupBy) (sameGroup_equivalence ..) rows)

/-- For each context, grouping terms and list of rows: the groups of the bag of the rows under
{name}`sameGroup` are the bags of the groups of the evaluator ({name}`groups`). Proof sketch: the
groups of the evaluator are a partition of the rows ({name}`groups_partition`): each row of a
group is the same as its first row, and the first rows of two groups are not the same; so
{name}`Bags.Bag.groupBy_eq_of_partition` applies. -/
theorem groupBy_ofList_groups (context : EvalContext) (terms : List (Expr × Collation))
    (rows : List (List Value)) :
    Bag.groupBy (sameGroup context terms) (sameGroup_equivalence ..) (Bag.ofList rows) =
      Bag.ofList ((groups context terms rows).map Bag.ofList) := by
  obtain ⟨perm, formed, apart⟩ := groups_partition context terms rows
  have equivalence := sameGroup_equivalence context terms
  have toFirst : ∀ group ∈ groups context terms rows, ∃ first, group.head? = some first ∧
      ∀ row ∈ group, sameGroup context terms row first = true := by
    intro group member
    obtain ⟨first, rest, rfl, later⟩ := formed group member
    refine ⟨first, rfl, fun row inGroup => ?_⟩
    rcases List.mem_cons.mp inGroup with rfl | inRest
    · exact equivalence.refl _
    · exact later row inRest
  refine Bag.groupBy_eq_of_partition _ _ rows _ ?_ ?_ ?_ perm.symm
  · intro group member
    obtain ⟨first, rest, rfl, _⟩ := formed group member
    exact List.cons_ne_nil first rest
  · intro group member a inA b inB
    obtain ⟨first, _, same⟩ := toFirst group member
    exact equivalence.trans (same a inA) (equivalence.symm (same b inB))
  · have pairs := List.pairwise_map.mp apart
    refine List.Pairwise.imp_of_mem (fun {earlier later} inEarlier inLater heads => ?_) pairs
    intro a inA b inB
    obtain ⟨e, he, sameE⟩ := toFirst earlier inEarlier
    obtain ⟨l, hl, sameL⟩ := toFirst later inLater
    cases sameAB : sameGroup context terms a b
    · rfl
    · have lateEarly := equivalence.trans (equivalence.symm (sameL b inB))
        (equivalence.trans (equivalence.symm sameAB) (sameE a inA))
      have := heads e he l hl
      simp [this] at lateEarly

/-- For each test {lit}`same` that is reflexive and each list of groups that are not empty and are
apart ({name}`GroupsApart`): no group is in the list twice.
Proof sketch: two equal groups at two positions have the same first row, and a reflexive test
puts that row in one group with itself. -/
theorem nodup_of_groupsApart {α : Type} {same : α → α → Bool} (refl : ∀ a, same a a = true)
    {found : List (List α)} (nonempty : ∀ group ∈ found, group ≠ [])
    (apart : GroupsApart same found) : found.Nodup := by
  refine (List.pairwise_map.mp apart).imp_of_mem fun {g h} inG _ heads equal => ?_
  subst equal
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (nonempty g inG)
  simpa [refl first] using heads first rfl first rfl

/-- For each context, query and list of rows: no group of the query ({name}`queryGroups`) is in the
list of groups twice. Without {lit}`GROUP BY` the list has one group.
Proof sketch: with {lit}`GROUP BY`, the groups are formed and apart ({name}`groups_partition`),
and {name}`sameGroup` is reflexive, so {name}`nodup_of_groupsApart` applies. -/
theorem queryGroups_nodup (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (queryGroups context query rows).Nodup := by
  unfold queryGroups
  split
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · obtain ⟨-, formed, apart⟩ := groups_partition context query.groupBy rows
    refine nodup_of_groupsApart (sameGroup_equivalence context query.groupBy).refl
      (fun group member => ?_) apart
    obtain ⟨first, rest, rfl, -⟩ := formed group member
    exact List.cons_ne_nil first rest

/-- For each list of distinct keys, list of values and pair of the keys with the values
({name}`List.zip`): the value of the key of the pair is the value of the pair.
Proof sketch: induction on the keys; a later key differs from the first key. -/
theorem lookup_zip_of_nodup {K V : Type} [BEq K] [LawfulBEq K] :
    ∀ {keys : List K} {values : List V}, keys.Nodup →
      ∀ p ∈ keys.zip values, (keys.zip values).lookup p.1 = some p.2
  | [], _, _, _, member | _ :: _, [], _, _, member => by simp at member
  | k :: keys, v :: values, nodup, p, member => by
    rw [List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have inKeys : p.1 ∈ keys := (List.of_mem_zip later).1
      have differ : (p.1 == k) = false := by
        simpa using fun e : p.1 = k => nodup.1 (e ▸ inKeys)
      simp only [List.zip_cons_cons, List.lookup_cons, differ]
      exact lookup_zip_of_nodup nodup.2 p later

end Belay.Sqlite.Model.Resolved
