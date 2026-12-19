module

import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.PossibleResults

public section

set_option doc.verso true

/-! A window certificate represents the rankings of any selected record bag. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- Rank the records, select a window within the tie groups and project their visible cells.
Use the full records so that hidden sort keys survive through the window. -/
def Query.rankWindowMeaning (q : Query) (records : Bag Record) : ND (Ranked (List Value)) := do
  let ranked ← Ranked.rank q.recordOrder records
  Ranked.map Prod.fst <$> ranked.window q.offset q.limit

/-- For every list of records the ranking obtained with any tie entries is permitted. A
nonmatching entry has no effect. Every chosen group is a permutation of the original group. -/
theorem Query.rankWindow_groups (q : Query) (rs : List Record) (c : BlockCertificate) :
    q.rankWindowMeaning (Bag.ofList rs) ((q.windowGroups rs c).map Bag.ofList) := by
  let gs := Ranked.rankLists q.recordOrder rs
  refine ⟨gs.map Bag.ofList, ?_, (Ranked.windowLists q.offset q.limit
    (Ranked.arrangeGroups c.ties gs)).map Bag.ofList, ?_, ?_⟩
  · rw [Ranked.rank_ofList _ q.recordOrder_total q.recordOrder_trans]
    rfl
  · exact (Ranked.window_iff ..).mpr ⟨_, Ranked.arrangeGroups_ofList .., rfl⟩
  · change (q.windowGroups rs c).map Bag.ofList = Ranked.map Prod.fst _
    simp [windowGroups, Ranked.map_groups, gs, Function.comp_def]

/-- Every ranking of a record list has a tie certificate that passes each permutation check
and gives that ranking. Distinct sorted groups have disjoint members, so each group finds
its own entry when the certificate is read. -/
theorem Query.exists_ties_of_rankWindow {q : Query} {rs : List Record} {r : Ranked (List Value)}
    (allowed : q.rankWindowMeaning (Bag.ofList rs) r) :
    ∃ c : BlockCertificate, c.groups = [] ∧ c.distinct = none ∧
      (c.ties.all fun xs => (Ranked.rankLists q.recordOrder rs).any (xs.isPerm ·)) = true ∧
      (q.windowGroups rs c).map Bag.ofList = r := by
  obtain ⟨rank, hr, w, hw, rfl⟩ := allowed
  rw [Ranked.rank_ofList _ q.recordOrder_total q.recordOrder_trans] at hr
  change rank = _ at hr
  subst rank
  obtain ⟨cs, same, rfl⟩ := (Ranked.window_iff ..).mp hw
  have lookup := Ranked.arrangeGroups_self _ cs (show ∀ g ∈ Ranked.rankLists q.recordOrder rs, g ≠ [] by
      rw [Ranked.rankLists_eq]
      exact Ranked.tieGroups_ne_nil _ _)
    (Ranked.rankLists_apart _ q.recordOrder_total q.recordOrder_trans rs) same
  change Ranked.arrangeGroups cs (Ranked.rankLists q.recordOrder rs) = cs at lookup
  refine ⟨{ ties := cs }, rfl, rfl, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro xs mem
    have inBags := List.mem_map_of_mem (f := Bag.ofList) mem
    rw [same] at inBags
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp inBags
    exact List.any_eq_true.mpr ⟨g, hg, List.isPerm_iff.mpr (Bag.ofList_eq_iff.mp eq.symm)⟩
  · simp [windowGroups, lookup, Ranked.map_groups, Function.comp_def]

end Belay.Sqlite.Model.Resolved
