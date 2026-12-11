module

public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Distinct
public import Belay.Sqlite.Model.Bags.Rank
public import Belay.Sqlite.Model.Bags.Slice
public import Belay.Sqlite.Model.Bags.TieGroups
public import Belay.Sqlite.Model.Bags.Window
import Belay.Sqlite.Model.Bags.RankedLaws
import Belay.Sqlite.Model.Bags.WindowLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.Distinct
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Rank
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Slice
import all Belay.Sqlite.Model.Bags.TieGroups
import all Belay.Sqlite.Model.Bags.Window

public section

set_option doc.verso true

/-!
# The list function of each choice step gives a permitted result

Each step of the module that chooses reads an arrangement of its rows. Its list function,
applied to a list of the rows, gives one result that the step permits. An evaluator that
computes on lists therefore gives a permitted result of each step: its sample.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- For each list function {lit}`f`, bag {lit}`b` and arrangement {lit}`l` of {lit}`b`: the step
{lit}`f <$> b.arrange` permits {lit}`f l`. This is the general form of the lemmas below.
Proof sketch: the arrangement {lit}`l` is the witness of the mapped step, and {lit}`f` applied to
{lit}`l` gives the claimed value by reflexivity. -/
theorem map_arrange_sample (f : List α → β) {b : Bag α} {l : List α} (h : b.arrange l) :
    (f <$> b.arrange) (f l) :=
  ⟨l, h, rfl⟩

/-- For each limit {lit}`n` and list {lit}`l`: LIMIT {lit}`n` on the bag of {lit}`l` permits the bag
of the first {lit}`n` rows of {lit}`l`. -/
theorem take_sample (n : Nat) (l : List α) : (ofList l).take n (ofList (l.take n)) :=
  map_arrange_sample _ rfl

/-- For each list function {lit}`f` and list {lit}`l`: the aggregate {lit}`f` of the bag of {lit}`l`
permits {lit}`f l`. -/
theorem aggregate_sample (f : List α → β) (l : List α) : (ofList l).aggregate f (f l) :=
  map_arrange_sample _ rfl

/-- For each Boolean comparison {lit}`same` and list {lit}`l`: DISTINCT under {lit}`same` on the bag
of {lit}`l` permits the bag of the rows that {name}`firstOfEach` keeps. In list order, it skips a
row when a row that it kept before compares true against it, and it keeps each other row. -/
theorem distinct_sample (same : α → α → Bool) (l : List α) :
    (ofList l).distinct same (ofList (firstOfEach same l)) :=
  map_arrange_sample _ rfl

end Bag

namespace Ranked
variable {α : Type}

/-- For each {lit}`le` and list {lit}`l`: ORDER BY {lit}`le` on the bag of {lit}`l` permits the tie
groups of the merge sort of {lit}`l`, each as a bag. -/
theorem rank_sample (le : α → α → Bool) (l : List α) :
    rank le (Bag.ofList l) ((tieGroups (ties le) (l.mergeSort le)).map Bag.ofList) :=
  Bag.map_arrange_sample _ rfl

/-- For each offset {lit}`skip`, limit {lit}`keep` and list {lit}`gs` of tie groups, each a list:
the window of the groups, each as a bag, permits a ranking that permits the slice of the
concatenation of {lit}`gs`. The rows that OFFSET and LIMIT take from the list of the rows are a
permitted result.
Proof sketch: the groups permit the concatenation ({name}`arrange_map_ofList`), and the lists of
the window are the slices of the lists of the groups ({name}`window_arrange`). -/
theorem window_sample (skip : Nat) (keep : Option Nat) (gs : List (List α)) :
    ∃ w, window skip keep (gs.map Bag.ofList) w ∧ arrange w (slice skip keep gs.flatten) := by
  have h : (slice skip keep <$> arrange (gs.map Bag.ofList)) (slice skip keep gs.flatten) :=
    ⟨_, arrange_map_ofList gs, rfl⟩
  rw [← window_arrange] at h
  exact h

end Ranked

end Belay.Sqlite.Model.Bags
