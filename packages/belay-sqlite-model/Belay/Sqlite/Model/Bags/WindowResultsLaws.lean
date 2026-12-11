module

public import Belay.Sqlite.Model.Bags.SqliteWindow
public import Belay.Sqlite.Model.Bags.Window
public import Belay.Sqlite.Model.Bags.WindowResults
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.SubBagsLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.SqliteWindow
import all Belay.Sqlite.Model.Bags.SubBags
import all Belay.Sqlite.Model.Bags.Window
import all Belay.Sqlite.Model.Bags.WindowResults

public section

set_option doc.verso true

/-!
# The laws of the results of a window over tie groups as lists

{name}`Belay.Sqlite.Model.Bags.Ranked.windowResults` lists exactly the results that
{name}`Belay.Sqlite.Model.Bags.Ranked.window` permits, also for SQLite's OFFSET and LIMIT.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For each decision of equality of bags, offset {lit}`skip`, limit {lit}`keep`, list of groups
{lit}`gs` and ranking {lit}`r`: {lit}`r` is in {lit}`windowResults skip keep gs` if and only if the
window of the groups of {lit}`gs`, each as a bag, permits {lit}`r`.
Proof sketch: induction on {lit}`gs`. Each case of {lit}`windowResults` is the case of
{name}`window` with the same condition, and the results of LIMIT on a group are the results of
{name}`Bag.take` ({name}`Bag.mem_subBagsOf`). -/
theorem mem_windowResults [DecidableEq (Bag α)] (skip : Nat) (keep : Option Nat)
    (gs : List (List α)) (r : Ranked α) :
    r ∈ windowResults skip keep gs ↔ window skip keep (gs.map Bag.ofList) r := by
  induction gs generalizing skip keep r with
  | nil => simp [windowResults, window]
  | cons g gs ih =>
    rw [List.map_cons]
    unfold windowResults window
    rw [Bag.card_ofList]
    split
    · exact ih ..
    · rcases keep with _ | _ | n
      · simp only [List.mem_map, Bag.mem_subBagsOf, ND.bind_apply, ND.pure_apply]
        exact ⟨fun ⟨kept, hk, e⟩ => ⟨kept, hk, e.symm⟩, fun ⟨kept, hk, e⟩ => ⟨kept, hk, e.symm⟩⟩
      · simp
      · simp only [List.mem_flatMap, List.mem_map, Bag.mem_subBagsOf, ih, ND.bind_apply,
          ND.pure_apply]
        constructor
        · rintro ⟨kept, hk, rest, hrest, rfl⟩
          exact ⟨kept, hk, rest, hrest, rfl⟩
        · rintro ⟨kept, hk, rest, hrest, rfl⟩
          exact ⟨kept, hk, rest, hrest, rfl⟩

/-- For each decision of equality of bags, all integers {lit}`offset` and {lit}`limit`, list of
groups {lit}`gs` and ranking {lit}`r`: {lit}`r` is a result of SQLite's OFFSET {lit}`offset` and
LIMIT {lit}`limit` over the groups of {lit}`gs` ({name}`sqliteOffset`, {name}`sqliteLimit`) if and only
if the window of the groups of {lit}`gs`, each as a bag, permits {lit}`r`.
Proof sketch: an instance of {name}`mem_windowResults`. -/
theorem mem_windowResults_sqlite [DecidableEq (Bag α)] (offset limit : Int)
    (gs : List (List α)) (r : Ranked α) :
    r ∈ windowResults (sqliteOffset offset) (sqliteLimit limit) gs ↔
      window (sqliteOffset offset) (sqliteLimit limit) (gs.map Bag.ofList) r :=
  mem_windowResults ..

end Ranked

end Belay.Sqlite.Model.Bags
