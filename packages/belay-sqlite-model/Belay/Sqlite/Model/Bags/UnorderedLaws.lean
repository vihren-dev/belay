module

public import Belay.Sqlite.Model.Bags.Canonical
public import Belay.Sqlite.Model.Bags.RankLists
public import Belay.Sqlite.Model.Bags.WindowResults
import Belay.Sqlite.Model.Bags.SampleLaws
import Belay.Sqlite.Model.Bags.SubBagsLaws
import Belay.Sqlite.Model.Bags.TieGroupsLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Canonical
import all Belay.Sqlite.Model.Bags.RankLists
import all Belay.Sqlite.Model.Bags.TieGroups
import all Belay.Sqlite.Model.Bags.WindowResults

public section

set_option doc.verso true

/-! A projection of unordered rows without a window cut. -/

namespace Belay.Sqlite.Model.Bags.Ranked

/-- For every list and projection, when every comparison holds, the whole window
gives exactly the canonical ranking of one bag of projected rows. Proof sketch:
the sort keeps the input order. A nonempty input forms one tie group, and taking
the entire group gives just its bag. Both empty rankings normalize to the same list. -/
theorem unordered_results {α β : Type} [DecidableEq β] [DecidableEq (Bag β)]
    (le : α → α → Bool) (always : ∀ a b, le a b = true) (project : α → β) (rows : List α) :
    (windowResults 0 none ((rankLists le rows).map (·.map project))).map canon =
      [canon [Bag.ofList (rows.map project)]] := by
  rw [rankLists, Resolved.stableSort_of_total _ always]
  by_cases empty : rows = []
  · rw [empty]
    rfl
  · have one : tieGroups (ties le) rows = [rows] := by
      simpa [tieGroups] using tieGroups_append (ties le) [] _ empty
        (fun _ _ _ _ => by simp [ties, always]) (by simp)
    have whole := Bag.subBagsOf_length (rows.map project)
    rw [one]
    rw [List.length_map] at whole
    simp [windowResults, empty, whole]

end Belay.Sqlite.Model.Bags.Ranked
