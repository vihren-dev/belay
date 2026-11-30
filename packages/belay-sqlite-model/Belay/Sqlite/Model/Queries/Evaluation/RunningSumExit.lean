import Belay.Sqlite.Model.Queries.Evaluation.RunningSumOrders

set_option doc.verso true

/-!
# A decidable test: which arrangements leave a range

{lit}`rangeExit` reads three sums of a list of weights and gives one of three cases. Its law,
{lit}`rangeExit_eq_iff`, says that it gives exactly the case that holds for the arrangements of
the rows, when the start and each weight are in the range. This file has no SQL types.
-/

namespace Belay.Sqlite.Model

variable {α : Type}

/-- The three cases for the arrangements of a list: in no arrangement, in some arrangements but
not all, or in each arrangement a running sum leaves the range. -/
inductive RangeExit where
  /-- No arrangement leaves the range. -/
  | never
  /-- Some arrangement leaves the range, and some arrangement does not. -/
  | sometimes
  /-- Each arrangement leaves the range. -/
  | always
  deriving DecidableEq, Repr

/-- The proposition that a case states about the arrangements of {lit}`rows`, for a property
{lit}`leaves` of a list:
- {name}`RangeExit.never`: no arrangement of {lit}`rows` has the property;
- {name}`RangeExit.sometimes`: some arrangement has it, and some arrangement does not;
- {name}`RangeExit.always`: each arrangement has it. -/
def RangeExit.Describes (outcome : RangeExit) (leaves : List α → Prop) (rows : List α) : Prop :=
  match outcome with
  | .never => ∀ arranged : List α, arranged.Perm rows → ¬ leaves arranged
  | .sometimes => (∃ arranged : List α, arranged.Perm rows ∧ leaves arranged) ∧
      ∃ arranged : List α, arranged.Perm rows ∧ ¬ leaves arranged
  | .always => ∀ arranged : List α, arranged.Perm rows → leaves arranged

/-- For each property and list: at most one case describes the arrangements. If
{lit}`first.Describes leaves rows` and {lit}`second.Describes leaves rows`, then
{lit}`first = second`. Proof sketch: {lit}`rows` is an arrangement of itself, so the cases
{name}`RangeExit.never` and {name}`RangeExit.always` contradict each other and
{name}`RangeExit.sometimes`. -/
theorem RangeExit.describes_unique {leaves : List α → Prop} {rows : List α}
    {first second : RangeExit} (h₁ : first.Describes leaves rows)
    (h₂ : second.Describes leaves rows) : first = second := by
  cases first <;> cases second <;> simp only [Describes] at h₁ h₂ <;> first
    | rfl
    | exact absurd (h₂ rows (.refl rows)) (h₁ rows (.refl rows))
    | exact absurd (h₁ rows (.refl rows)) (h₂ rows (.refl rows))
    | (obtain ⟨_, a, p, h⟩ := h₂; exact absurd (h₁ a p) h)
    | (obtain ⟨⟨a, p, h⟩, _⟩ := h₂; exact absurd h (h₁ a p))
    | (obtain ⟨_, a, p, h⟩ := h₁; exact absurd (h₂ a p) h)
    | (obtain ⟨⟨a, p, h⟩, _⟩ := h₁; exact absurd h (h₂ a p))

/-- For each case, list and two properties that agree on each arrangement of {lit}`rows`: the case
describes the arrangements for the first property if and only if it does for the second.
Proof sketch: rewrite each arrangement. -/
theorem RangeExit.describes_congr (outcome : RangeExit) {first second : List α → Prop}
    {rows : List α}
    (same : ∀ arranged : List α, arranged.Perm rows → (first arranged ↔ second arranged)) :
    outcome.Describes first rows ↔ outcome.Describes second rows := by
  cases outcome <;> simp only [Describes]
  · exact forall_congr' fun a => forall_congr' fun p => not_congr (same a p)
  · exact and_congr (exists_congr fun a => and_congr_right fun p => same a p)
      (exists_congr fun a => and_congr_right fun p => not_congr (same a p))
  · exact forall_congr' fun a => forall_congr' fun p => same a p

/-- The test. For bounds {lit}`low` and {lit}`high`, a start and a list of weights, it gives:
- {name}`RangeExit.always` when the start plus the sum of the weights is outside the range;
- else {name}`RangeExit.never` when the start plus the {name}`negativePart` is at least
  {lit}`low` and the start plus the {name}`positivePart` is at most {lit}`high`;
- else {name}`RangeExit.sometimes`.

For example, over the range of 64-bit integers from zero, the weights
{lit}`[9223372036854775807, 1, -1]` give {name}`RangeExit.sometimes`. -/
def rangeExit (low high start : Int) (weights : List Int) : RangeExit :=
  if low ≤ start + weights.sum ∧ start + weights.sum ≤ high then
    if low ≤ start + negativePart weights ∧ start + positivePart weights ≤ high then .never
    else .sometimes
  else .always

/-- The law of the test. For all bounds, start, weight function and list {lit}`rows`: if the start
is in the range and the weight of each row is in the range, then {name}`rangeExit` of the weights
describes the arrangements of {lit}`rows` for the property "some running sum of the weights from
the start leaves the range".
The premise on the weights is necessary: the weights {lit}`[2^64, -(2^64)]` over the 64-bit range
have the sum zero, but each of the two arrangements leaves the range at its first row, and the
test gives {name}`RangeExit.sometimes`.
Proof sketch: a running sum of a whole arrangement is the start plus the sum, so a sum outside
the range makes each arrangement leave it. Else the greedy arrangement stays
({name}`exists_staysWithin`), and {name}`staysWithin_each_iff` decides whether each arrangement
stays. -/
theorem rangeExit_describes (low high start : Int) (weight : α → Int) (rows : List α)
    (startIn : low ≤ start ∧ start ≤ high)
    (inRange : ∀ a ∈ rows, low ≤ weight a ∧ weight a ≤ high) :
    (rangeExit low high start (rows.map weight)).Describes
      (fun arranged => ¬ StaysWithin low high start (arranged.map weight)) rows := by
  have sumPerm : ∀ arranged : List α, arranged.Perm rows →
      (arranged.map weight).sum = (rows.map weight).sum := fun _ p => int_sum_perm (p.map weight)
  unfold rangeExit
  split
  · rename_i total
    obtain ⟨greedy, greedyPerm, greedyStays⟩ :=
      exists_staysWithin low high weight _ rows rfl inRange
      start startIn.1 startIn.2 total.1 total.2
    split
    · rename_i parts
      exact fun a p leaves =>
        leaves ((staysWithin_each_iff low high start weight rows).mpr parts a p)
    · rename_i parts
      refine ⟨?_, greedy, greedyPerm, fun leaves => leaves greedyStays⟩
      exact Classical.byContradiction fun none => parts <|
        (staysWithin_each_iff low high start weight rows).mp fun a p =>
          Classical.byContradiction fun leaves => none ⟨a, p, leaves⟩
  · rename_i total
    intro a p stays
    have whole :=
      (show StaysWithin low high start ((a.map weight) ++ []) by simpa using stays).append_sum
    exact total (by rw [← sumPerm a p]; exact whole)

/-- The test is exact. For all bounds, start, weight function, list {lit}`rows` and case
{lit}`outcome`, with the start and each weight in the range: {name}`rangeExit` of the weights gives
{lit}`outcome` if and only if {lit}`outcome` describes the arrangements of {lit}`rows` for the
property "some running sum leaves the range". Proof sketch: {name}`rangeExit_describes` and
{name}`RangeExit.describes_unique`. -/
theorem rangeExit_eq_iff (low high start : Int) (weight : α → Int) (rows : List α)
    (startIn : low ≤ start ∧ start ≤ high)
    (inRange : ∀ a ∈ rows, low ≤ weight a ∧ weight a ≤ high)
    (outcome : RangeExit) :
    rangeExit low high start (rows.map weight) = outcome ↔
      outcome.Describes (fun arranged => ¬ StaysWithin low high start (arranged.map weight)) rows :=
  have holds := rangeExit_describes low high start weight rows startIn inRange
  ⟨fun h => h ▸ holds, fun h => RangeExit.describes_unique holds h⟩

end Belay.Sqlite.Model
