set_option doc.verso true

/-!
# A running sum that stays in a range

A running sum adds integers one by one to a start value. This file has no SQL types: it states
when each running sum of a list stays in a closed range {lit}`[low, high]`, and that two sums
decide whether each arrangement of the list stays in the range: the sum of the positive integers
and the sum of the negative integers. {lit}`SUM` of SQLite is such a running sum over the range of
64-bit integers ({lit}`SumOrderTest.lean`).
-/

namespace Belay.Sqlite.Model

/-- Each running sum of {lit}`weights` from {lit}`start` is in the range from {lit}`low` to
{lit}`high`: for each number {lit}`k`, {lit}`start` plus the sum of the first {lit}`k` integers.
The start itself ({lit}`k = 0`) and the start plus the whole sum (each {lit}`k` at least the
length) are such running sums. -/
def StaysWithin (low high start : Int) (weights : List Int) : Prop :=
  ∀ k, low ≤ start + (weights.take k).sum ∧ start + (weights.take k).sum ≤ high

/-- The sum of the positive integers of a list. For example, it is {lit}`3` for
{lit}`[2, -5, 1]`. -/
def positivePart (weights : List Int) : Int := (weights.filter (0 < ·)).sum

/-- The sum of the negative integers of a list. For example, it is {lit}`-5` for
{lit}`[2, -5, 1]`. -/
def negativePart (weights : List Int) : Int := (weights.filter (· < 0)).sum

/-- For all lists {lit}`l` and {lit}`m` of integers: if {lit}`m` is a permutation of {lit}`l`, the
two sums are equal. Proof sketch: induction on the permutation. -/
theorem int_sum_perm {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For each list: {name}`positivePart` is at least zero and {name}`negativePart` is at most
zero. Proof sketch: induction on the list. -/
theorem parts_sign (weights : List Int) : 0 ≤ positivePart weights ∧ negativePart weights ≤ 0 := by
  induction weights with
  | nil => simp [positivePart, negativePart]
  | cons x rest ih =>
    simp only [positivePart, negativePart, List.filter_cons] at ih ⊢
    split <;> split <;> simp only [List.sum_cons, decide_eq_true_eq] at * <;> omega

/-- For each integer {lit}`x` and list {lit}`rest`: the parts of {lit}`x :: rest` are the parts of
{lit}`rest`, with {lit}`x` added to the positive part when it is positive, and to the negative
part when it is negative. Proof sketch: unfold the filters. -/
theorem parts_cons (x : Int) (rest : List Int) :
    positivePart (x :: rest) = (if 0 < x then x else 0) + positivePart rest ∧
    negativePart (x :: rest) = (if x < 0 then x else 0) + negativePart rest := by
  by_cases positive : 0 < x <;> by_cases negative : x < 0 <;>
    simp [positivePart, negativePart, positive, negative]

/-- For all permutations {lit}`m` of a list {lit}`l`: the two lists have the same
{name}`positivePart` and the same {name}`negativePart`. Proof sketch: the filters of the two lists
are permutations of each other, and so their sums are equal. -/
theorem parts_perm {l m : List Int} (p : l.Perm m) :
    positivePart l = positivePart m ∧ negativePart l = negativePart m :=
  ⟨int_sum_perm (p.filter _), int_sum_perm (p.filter _)⟩

/-- For all bounds, start, integer {lit}`x` and list {lit}`rest`: each running sum of
{lit}`x :: rest` from {lit}`start` stays in the range if and only if {lit}`start` is in the range
and each running sum of {lit}`rest` from {lit}`start + x` stays in the range. Proof sketch: the
first {lit}`k + 1` integers of {lit}`x :: rest` are {lit}`x` and the first {lit}`k` of
{lit}`rest`. -/
theorem staysWithin_cons (low high start x : Int) (rest : List Int) :
    StaysWithin low high start (x :: rest) ↔
      (low ≤ start ∧ start ≤ high) ∧ StaysWithin low high (start + x) rest := by
  constructor
  · intro stays
    refine ⟨by simpa using stays 0, fun k => ?_⟩
    have := stays (k + 1)
    simp only [List.take_succ_cons, List.sum_cons] at this
    omega
  · rintro ⟨first, later⟩ k
    cases k with
    | zero => simpa using first
    | succ k =>
      have := later k
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- For all bounds, start and list: each running sum of the empty list from {lit}`start` stays in
the range if and only if {lit}`start` is in the range. Proof sketch: each first part is empty. -/
theorem staysWithin_nil (low high start : Int) :
    StaysWithin low high start [] ↔ low ≤ start ∧ start ≤ high := by
  simp [StaysWithin]

/-- For all bounds, start and lists {lit}`first` and {lit}`rest`: if each running sum of
{lit}`first ++ rest` stays in the range, then {lit}`start` plus the sum of {lit}`first` is in the
range. With an empty {lit}`rest`, the start plus the whole sum is in the range. Proof sketch: it is
the running sum after the length of {lit}`first`. -/
theorem StaysWithin.append_sum {low high start : Int} {first rest : List Int}
    (stays : StaysWithin low high start (first ++ rest)) :
    low ≤ start + first.sum ∧ start + first.sum ≤ high := by
  simpa [List.take_left'] using stays first.length

/-- For all bounds, start and list {lit}`weights`: if {lit}`start` plus the
{name}`negativePart` is at least {lit}`low`, and {lit}`start` plus the {name}`positivePart` is at
most {lit}`high`, then each running sum of {lit}`weights` from {lit}`start` stays in the range.
Each arrangement of {lit}`weights` has the same two parts, so this holds for each arrangement.
Proof sketch: each running sum is between {lit}`start` plus the negative part and {lit}`start`
plus the positive part; induction on the list with {name}`staysWithin_cons`. -/
theorem staysWithin_of_parts (low high : Int) (weights : List Int) : ∀ start : Int,
    low ≤ start + negativePart weights → start + positivePart weights ≤ high →
    StaysWithin low high start weights := by
  induction weights with
  | nil =>
    intro start lower upper
    simp only [positivePart, negativePart, List.filter_nil, List.sum_nil] at lower upper
    exact (staysWithin_nil ..).mpr ⟨by omega, by omega⟩
  | cons x rest ih =>
    intro start lower upper
    obtain ⟨positive, negative⟩ := parts_cons x rest
    have sign := parts_sign rest
    rw [positive] at upper
    rw [negative] at lower
    refine (staysWithin_cons ..).mpr ⟨⟨?_, ?_⟩, ih _ ?_ ?_⟩ <;> split at upper <;>
      split at lower <;> omega

end Belay.Sqlite.Model
