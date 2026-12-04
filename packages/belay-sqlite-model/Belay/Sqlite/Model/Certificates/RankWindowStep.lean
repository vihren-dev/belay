import Belay.Sqlite.Model.Certificates.WindowCertainty
import Belay.Sqlite.Model.Certificates.CertaintyChain
import Belay.Sqlite.Model.Certificates.CertaintyParts
import Belay.Sqlite.Model.Certificates.Transport
import Belay.Sqlite.Model.Bags.ArrangeGroups
import Belay.Sqlite.Model.Bags.TieGroupsApart

set_option doc.verso true

/-!
# ORDER BY and then OFFSET and LIMIT, with one list of arrangements as the choice

{lit}`Step.rank le` is ORDER BY with the order {lit}`le` as a step that does not choose: its run
is the tie groups of the insertion sort ({name}`Belay.Sqlite.Model.Bags.Ranked.rankLists`).
{lit}`Step.rankWindow` chains it with the window step
({name}`Belay.Sqlite.Model.Certificates.Step.window`) and takes as its choice a list of
arrangements: each tie group that is a permutation of an entry is arranged as the entry, and the
other groups stay as they are ({name}`Belay.Sqlite.Model.Bags.Ranked.arrangeGroups`). This is
the form of the {lit}`ties` field of a block certificate, so each list of arrangements is a valid
choice, and each arrangement of the groups is one of them, because the tie groups of a sorted
list do not share rows.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {α : Type}

/-- ORDER BY with the order {lit}`le` as a step that does not choose: the input is a list of rows,
the run is the tie groups of {name}`Ranked.rankLists`, and the meaning is {name}`Ranked.rank`. -/
def rank (le : α → α → Bool) : Step (List α) Unit (List (List α)) (Bag α) (Ranked α) :=
  det Bag.ofList (·.map Bag.ofList) (Ranked.rank le) (Ranked.rankLists le)

/-- For each total and transitive order {lit}`le`, the rank step is lawful: ORDER BY on the bag
of a list permits only the groups of {name}`Ranked.rankLists`, each as a bag
({name}`Ranked.rank_ofList`). -/
theorem lawful_rank {le : α → α → Bool} (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) : (rank le).Lawful :=
  (lawful_det ..).mpr (Ranked.rank_ofList le total trans)

variable [BEq α]

/-- The choice of the chain of the rank and the window steps for which the list of
arrangements {lit}`a` stands on the input {lit}`l`: the tie groups of {lit}`l`, each arranged by
an entry of {lit}`a` that is a permutation of it ({name}`Ranked.arrangeGroups`). -/
def rankWindowInto (le : α → α → Bool) (l : List α) (a : List (List α)) :
    Unit × List (List α) :=
  ((), Ranked.arrangeGroups a (Ranked.rankLists le l))

/-- ORDER BY with the order {lit}`le` and then OFFSET {lit}`skip` and LIMIT {lit}`keep`. The
choice is a list of arrangements ({name}`rankWindowInto`); the default choice is the empty list,
which keeps each group as the insertion sort gives it. -/
def rankWindow (le : α → α → Bool) (skip : Nat) (keep : Option Nat) :
    Step (List α) (List (List α)) (List (List α)) (Bag α) (Ranked α) :=
  ((rank le).chain (window skip keep)).transport (rankWindowInto le) fun _ _ => []

/-- For each order, window, list {lit}`l` and list of arrangements {lit}`a`, valid or not: the
rows of the run, in order, are the slice of the tie groups of {lit}`l` arranged by {lit}`a`, in
order ({name}`window_flatten`). -/
theorem rankWindow_flatten (le : α → α → Bool) (skip : Nat) (keep : Option Nat) (l : List α)
    (a : List (List α)) : ((rankWindow le skip keep).stepWith l a).flatten =
      slice skip keep (Ranked.arrangeGroups a (Ranked.rankLists le l)).flatten :=
  window_flatten skip keep (Ranked.rankLists le l) _

/-- For each order, window and list {lit}`l`: the default choice is the empty list, and its run
is the window of the tie groups of {lit}`l`. -/
theorem rankWindow_sample (le : α → α → Bool) (skip : Nat) (keep : Option Nat) (l : List α) :
    (rankWindow le skip keep).default l = [] ∧
      (rankWindow le skip keep).sample l = Ranked.windowLists skip keep (Ranked.rankLists le l) :=
  ⟨rfl, by simp [sample, rankWindow, transport, rankWindowInto, chain, rank, det, window]⟩

variable [LawfulBEq α]

/-- For each Boolean equality that agrees with equality, order, window, list {lit}`l` and list of
arrangements {lit}`a`: {lit}`a` is a valid choice on {lit}`l`. Each arranged group is a
permutation of its group ({name}`Ranked.arrangeGroups_ofList`). -/
theorem rankWindow_valid (le : α → α → Bool) (skip : Nat) (keep : Option Nat) (l : List α)
    (a : List (List α)) : (rankWindow le skip keep).valid l a = true := by
  show (true && (arrange : Step (List α) _ _ _ (List α)).validEach _ _) = true
  rw [Bool.true_and, validEach_arrange_iff]
  exact Ranked.arrangeGroups_ofList a _

/-- For each Boolean equality that agrees with equality, total and transitive order {lit}`le`,
window and list {lit}`l`: each arrangement {lit}`cs` of the tie groups of {lit}`l` (one
permutation of each group, in order) is the choice that {lit}`cs` stands for as a list of
arrangements.
Proof sketch: the tie groups are not empty ({name}`Ranked.tieGroups_ne_nil`) and do not share
rows ({name}`Ranked.rankLists_apart`), so {name}`Ranked.arrangeGroups_self` applies. -/
theorem rankWindowInto_self {le : α → α → Bool} (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (l : List α)
    (cs : List (List α)) (e : cs.map Bag.ofList = (Ranked.rankLists le l).map Bag.ofList) :
    rankWindowInto le l cs = ((), cs) := by
  simp only [rankWindowInto, Prod.mk.injEq, true_and]
  exact Ranked.arrangeGroups_self _ cs (Ranked.tieGroups_ne_nil _ _)
    (Ranked.rankLists_apart le total trans l) e

/-- For each Boolean equality that agrees with equality, total and transitive order {lit}`le`,
offset {lit}`skip` and limit {lit}`keep`: ORDER BY and then the window, with lists of arrangements
as choices, is lawful.
Proof sketch: the chain is lawful ({name}`lawful_chain`, {name}`lawful_rank`,
{name}`lawful_window`). A valid choice of the chain is an arrangement {lit}`cs` of the groups,
and {lit}`cs` as a list of arrangements stands for it ({name}`rankWindowInto_self`), so
{name}`lawful_transport_iff` applies. -/
theorem lawful_rankWindow {le : α → α → Bool} (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) : (rankWindow le skip keep).Lawful := by
  have chained := lawful_chain (lawful_rank total trans) (lawful_window (α := α) skip keep)
    fun _ => rfl
  refine (lawful_transport_iff chained _ _).mpr ⟨fun l c v => ⟨c.2, ?_, ?_⟩, fun l => ?_⟩
  · exact rankWindow_valid le skip keep l c.2
  · have e : c.2.map Bag.ofList = (Ranked.rankLists le l).map Bag.ofList := by
      simp only [chain] at v
      exact (validEach_arrange_iff _ _).mp v
    rw [rankWindowInto_self total trans l c.2 e]
  · exact rankWindow_valid le skip keep l []

end Step

/-- The certainty test of ORDER BY and then the window: the window test
({name}`Step.windowCertain`) on the tie groups of the input. It is the certainty test of the
chain of {name}`CertaintyTest.det` and {name}`CertaintyTest.window`, transported. -/
def CertaintyTest.rankWindow {α : Type} [BEq α] [LawfulBEq α] (le : α → α → Bool) (skip : Nat)
    (keep : Option Nat) : CertaintyTest (Step.rankWindow le skip keep) :=
  ((CertaintyTest.det _ _ _ _).chain (CertaintyTest.window skip keep) (fun _ => rfl)
    (Step.lawful_window skip keep) fun _ => rfl).transport _ _

/-- For each Boolean equality that agrees with equality, order, window and list {lit}`l`: the
certainty test of ORDER BY and then the window is the window test on the tie groups of {lit}`l`.
Proof sketch: unfolding the transport and the chain gives the test of the rank step, which is
{lean}`true`, and the window test on the sample of the rank step, which is
{name}`Ranked.rankLists`. -/
theorem CertaintyTest.rankWindow_test {α : Type} [BEq α] [LawfulBEq α] (le : α → α → Bool)
    (skip : Nat) (keep : Option Nat) (l : List α) :
    (CertaintyTest.rankWindow le skip keep).test l =
      Step.windowCertain skip keep (Ranked.rankLists le l) := by
  simp [CertaintyTest.rankWindow, CertaintyTest.transport, CertaintyTest.chain,
    CertaintyTest.det, CertaintyTest.window, Step.sample, Step.det]

end Belay.Sqlite.Model.Certificates
