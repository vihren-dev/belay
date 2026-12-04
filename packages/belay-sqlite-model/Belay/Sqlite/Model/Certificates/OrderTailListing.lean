import Belay.Sqlite.Model.Certificates.OrderTail
import Belay.Sqlite.Model.Bags.WindowMap

set_option doc.verso true

/-!
# The meaning of the tail of a block as a window over tie groups

When the DISTINCT step of the tail of a block
({name}`Belay.Sqlite.Model.Certificates.Step.orderTail`) is certain on its input, the tail chooses
only in the window: its meaning is the window of OFFSET and LIMIT over the tie groups of the
DISTINCT sample, each row projected ({lit}`Step.orderTail_meaning_of_test`). A list evaluator
that enumerates the window over these groups
({lit}`Ranked.windowResults`) thus lists exactly the meaning of the tail.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step

variable {α β : Type}

/-- For each total and transitive order {lit}`le`, window and list {lit}`l`: ORDER BY and then the
window on the bag of {lit}`l` permit exactly the results of the window of the tie groups of
{lit}`l` ({name}`Ranked.rankLists`), each as a bag. This holds for each {name}`BEq` instance on
the row type; the theorem does not assume that the instance agrees with equality
({name}`LawfulBEq`).
Proof sketch: the meaning of the step is the rank of the bag and then the window, and the rank of
the bag of a list is one ranking ({name}`Ranked.rank_ofList`). -/
theorem rankWindow_meaning [BEq α] {le : α → α → Bool} (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) (l : List α) :
    (rankWindow le skip keep).meaning (Bag.ofList l) =
      Ranked.window skip keep ((Ranked.rankLists le l).map Bag.ofList) := by
  show Ranked.rank le (Bag.ofList l) >>= (Ranked.window skip keep ·) = _
  rw [Ranked.rank_ofList le total trans, pure_bind]

/-- For each Boolean equality that agrees with equality, optional DISTINCT relation
{lit}`same?`, list {lit}`l` on which the certainty test of DISTINCT is true
({name}`CertaintyTest.distinctOr`), total and transitive order {lit}`le`, window and projection
{lit}`project`: the meaning of the tail on the bag of {lit}`l` is the window of OFFSET {lit}`skip`
and LIMIT {lit}`keep` over the tie groups of the DISTINCT sample by {lit}`le`, each group the bag
of its projected rows. On a list on which the test is false, the theorem says nothing.
Proof sketch: the certain DISTINCT step permits only the bag of its sample
({name}`CertaintyTest.meaning_eq_sample`); ORDER BY and the window then give the window of the tie
groups ({name}`rankWindow_meaning`), and the projection after the window is the window of the
projected groups ({name}`Ranked.window_map`). -/
theorem orderTail_meaning_of_test [BEq α] [LawfulBEq α] (same? : Option (α → α → Bool))
    {le : α → α → Bool} (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) (project : α → β) {l : List α}
    (certain : (CertaintyTest.distinctOr same?).test l = true) :
    (orderTail same? le skip keep project).meaning (Bag.ofList l) =
      Ranked.window skip keep ((Ranked.rankLists le ((distinctOr same?).sample l)).map
        fun group => Bag.ofList (group.map project)) := by
  have form : (distinctOr same?).form l = Bag.ofList l := by cases same? <;> rfl
  have shown : (distinctOr same?).shown ((distinctOr same?).sample l) =
      Bag.ofList ((distinctOr same?).sample l) := by cases same? <;> rfl
  have distinctOnly := (CertaintyTest.distinctOr same?).meaning_eq_sample
    (lawful_distinctOr same?) certain
  rw [form, shown] at distinctOnly
  show Ranked.map project <$> ((distinctOr same?).meaning (Bag.ofList l) >>=
    (rankWindow le skip keep).meaning) = _
  rw [distinctOnly, pure_bind]
  show Ranked.map project <$> (rankWindow le skip keep).meaning
    (Bag.ofList ((distinctOr same?).sample l)) = _
  rw [rankWindow_meaning total trans, Ranked.window_map]
  simp only [Ranked.map, List.map_map]
  rfl

end Step

end Belay.Sqlite.Model.Certificates
