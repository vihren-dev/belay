import Belay.Sqlite.Model.Bags.SqliteWindow
import Belay.Sqlite.Model.Bags.SubBags

set_option doc.verso true

/-!
# The results of a window over tie groups as lists

{name}`Belay.Sqlite.Model.Bags.Ranked.window` gives the meaning of OFFSET and LIMIT over ranked
rows. A model that has the tie groups as lists lists the same results with
{lit}`windowResults`: the groups before the offset are skipped, and a group that the window
cuts gives each result of LIMIT on its rows ({name}`Belay.Sqlite.Model.Bags.Bag.subBagsOf`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- The results of OFFSET {lit}`skip` and LIMIT {lit}`keep` over the tie groups {lit}`gs`, each group a
list. {lit}`none` is no LIMIT. A group with at most {lit}`skip` rows is skipped. The first group
with more rows gives each result of LIMIT on its rows with the number of rows that the window
keeps; the later groups are kept, or get the rest of the limit. For example, OFFSET 1 and
LIMIT 1 over the groups {lit}`[[a, b], [c]]` give the results {lit}`[{a}]` and {lit}`[{b}]`. With
no OFFSET and no LIMIT, use {lit}`skip := 0` and {lit}`keep := none`: the one result is the
groups as bags from the first group that is not empty on; the empty groups before it are
skipped, as {name}`window` skips them. -/
def windowResults [DecidableEq (Bag α)] : Nat → Option Nat → List (List α) → List (Ranked α)
  | _, _, [] => [[]]
  | skip, keep, g :: gs =>
    if g.length ≤ skip then windowResults (skip - g.length) keep gs
    else match keep with
      | none => (Bag.subBagsOf (g.length - skip) g).map (· :: gs.map Bag.ofList)
      | some 0 => [[]]
      | some (n + 1) =>
        (Bag.subBagsOf (min (n + 1) (g.length - skip)) g).flatMap fun kept =>
          (windowResults 0 (some (n + 1 - min (n + 1) (g.length - skip))) gs).map (kept :: ·)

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
