import Belay.Sqlite.Model.Queries.Evaluation.SelectGroupRules
import Belay.Sqlite.Model.Bags.GroupByLaws
import Belay.Sqlite.Model.Certificates.Step

set_option doc.verso true

/-!
# The step that puts the rows of an aggregate query into groups

{lit}`groupingStep context query` takes the rows that {lit}`WHERE` keeps to the groups of the
query (ADR 0035, D4). Its meaning is the bag of the groups as bags: all rows as one group without
{lit}`GROUP BY`, else the classes of the rows under the grouping terms
({name}`Belay.Sqlite.Model.Bags.Bag.groupBy`). Its run is
{name}`Belay.Sqlite.Model.Resolved.queryGroups`, and the partition rule of the groups
({name}`Belay.Sqlite.Model.Resolved.groups_partition`) gives its law.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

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

/-- The step that puts the rows of an aggregate query into groups: its run is
{name}`queryGroups`, and its result is the bag of the groups as bags. It does not choose. -/
def groupingStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) Unit (List (List (List Value))) (Bag (List Value))
      (Bag (Bag (List Value))) :=
  Step.det Bag.ofList (fun groups => Bag.ofList (groups.map Bag.ofList))
    (groupsMeaning context query) (queryGroups context query)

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

/-- For each context and query: the grouping step is lawful. Proof sketch: without
{lit}`GROUP BY` the one group is the bag of the rows; else {name}`groupBy_ofList_groups`. -/
theorem groupingStep_lawful (context : EvalContext) (query : Query) :
    (groupingStep context query).Lawful := by
  refine (Step.lawful_det ..).mpr fun rows => ?_
  unfold groupsMeaning queryGroups
  split
  · rfl
  · rw [groupBy_ofList_groups]

end Belay.Sqlite.Model.Resolved
