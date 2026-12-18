module

public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.AggregateEvaluationLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.AggregateEvaluationLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation

public section

set_option doc.verso true

/-!
# A running sum that stays in a range

A running sum adds integers one by one to a start value. This file has no SQL types: it states
when each running sum of a list stays in a closed range {lit}`[low, high]`, and that two sums
decide whether each arrangement of the list stays in the range: the sum of the positive integers
and the sum of the negative integers. {lit}`SUM` of SQLite is such a running sum over the range of
64-bit integers ({lit}`SumOrderLaws.lean`).
-/

namespace Belay.Sqlite.Model

/-- Each running sum of {lit}`weights` from {lit}`start` is in the range from {lit}`low` to
{lit}`high`: for each number {lit}`k`, {lit}`start` plus the sum of the first {lit}`k` integers.
The start itself ({lit}`k = 0`) and the start plus the whole sum (each {lit}`k` at least the
length) are such running sums. -/
def StaysWithin (low high start : Int) (weights : List Int) : Prop :=
  ∀ k, low ≤ start + (weights.take k).sum ∧ start + (weights.take k).sum ≤ high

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

/-!
# Which arrangements of a list leave a range

The rows of a list have integer weights, and a running sum adds the weights in the order of the
list. Over all arrangements of the rows, exactly one of three cases holds: no arrangement leaves
the range, each arrangement leaves it, or some do and some do not. {lit}`rangeExit` decides the
case from three sums, and {lit}`rangeExit_eq_iff` proves that it gives the case that holds, when
the start and each weight are in the range. This file has no SQL types.
-/

variable {α : Type}

/-- For all bounds, start, weight function and list {lit}`rows`: each arrangement of {lit}`rows`
keeps each running sum of its weights from {lit}`start` in the range if and only if {lit}`start`
plus the {name}`negativePart` of the weights is at least {lit}`low` and {lit}`start` plus the
{name}`positivePart` is at most {lit}`high`. No premise on the weights is necessary.
Proof sketch: the two parts bound each running sum ({name}`staysWithin_of_parts`); the arrangement
with the positive weights first reaches the positive part, and the arrangement with the negative
weights first reaches the negative part. -/
theorem staysWithin_each_iff (low high start : Int) (weight : α → Int) (rows : List α) :
    (∀ arranged : List α, arranged.Perm rows → StaysWithin low high start (arranged.map weight)) ↔
      low ≤ start + negativePart (rows.map weight) ∧
        start + positivePart (rows.map weight) ≤ high := by
  constructor
  · intro each
    have upper := each _ (List.filter_append_perm (fun a => decide (0 < weight a)) rows)
    have lower := each _ (List.filter_append_perm (fun a => decide (weight a < 0)) rows)
    rw [List.map_append] at upper lower
    have upper := upper.append_sum
    have lower := lower.append_sum
    simp only [positivePart, negativePart, List.filter_map]
    exact ⟨lower.1, upper.2⟩
  · rintro ⟨lower, upper⟩ arranged p
    obtain ⟨positive, negative⟩ := parts_perm (p.map weight)
    exact staysWithin_of_parts low high _ start (by omega) (by omega)

/-- For each weight function and list {lit}`rows`: if each weight is at least zero, the sum of the
weights is at least zero; if each weight is at most zero, the sum is at most zero. Proof sketch:
induction on the list. -/
private theorem sum_map_sign (weight : α → Int) (rows : List α) :
    ((∀ a ∈ rows, 0 ≤ weight a) → 0 ≤ (rows.map weight).sum) ∧
      ((∀ a ∈ rows, weight a ≤ 0) → (rows.map weight).sum ≤ 0) := by
  induction rows with
  | nil => simp
  | cons x rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons]
    exact ⟨fun ⟨first, later⟩ => by have := ih.1 later; omega,
      fun ⟨first, later⟩ => by have := ih.2 later; omega⟩

/-- The greedy arrangement. For all bounds, weight function, number {lit}`n`, list {lit}`rows` of
length {lit}`n` and start: if each weight is in the range, the start is in the range, and the start
plus the sum of the weights is in the range, then some arrangement of {lit}`rows` keeps each
running sum from {lit}`start` in the range.
Proof sketch: induction on {lit}`n`. Put first a row whose weight moves the sum toward zero: a
weight at most zero when the sum is at least zero, a positive weight when the sum is negative. The
new sum is between the old sum and that weight, so in the range. When no such row is left, each
later weight has the sign of the sum, so the running sums move in one direction to the total. -/
theorem exists_staysWithin (low high : Int) (weight : α → Int) (n : Nat) : ∀ (rows : List α),
    rows.length = n → (∀ a ∈ rows, low ≤ weight a ∧ weight a ≤ high) → ∀ start : Int,
    low ≤ start → start ≤ high → low ≤ start + (rows.map weight).sum →
    start + (rows.map weight).sum ≤ high →
    ∃ arranged : List α, arranged.Perm rows ∧ StaysWithin low high start (arranged.map weight) := by
  induction n with
  | zero =>
    intro rows length _ start lower upper _ _
    rw [List.eq_nil_of_length_eq_zero length]
    exact ⟨[], .nil, (staysWithin_nil ..).mpr ⟨lower, upper⟩⟩
  | succ n ih =>
    intro rows length inRange start lower upper totalLower totalUpper
    by_cases good : ∃ a ∈ rows, (0 ≤ start ∧ weight a ≤ 0) ∨ (start < 0 ∧ 0 < weight a)
    · obtain ⟨a, member, toward⟩ := good
      have bounds := inRange a member
      obtain ⟨before, after, rfl⟩ := List.append_of_mem member
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        at totalLower totalUpper
      obtain ⟨arranged, p, stays⟩ := ih (before ++ after) (by simp at length ⊢; omega)
        (fun b m => inRange b (by rcases List.mem_append.mp m with m | m <;> simp [m]))
        (start + weight a) (by omega) (by omega)
        (by simp only [List.map_append, List.sum_append]; omega)
        (by simp only [List.map_append, List.sum_append]; omega)
      exact ⟨a :: arranged, (p.cons a).trans List.perm_middle.symm,
        (staysWithin_cons ..).mpr ⟨⟨lower, upper⟩, stays⟩⟩
    · match rows, length with
      | a :: rest, length =>
        have bounds := inRange a (List.mem_cons_self ..)
        have sign := fun b m => fun h => good ⟨b, List.mem_cons_of_mem a m, h⟩
        have head := fun h => good ⟨a, List.mem_cons_self .., h⟩
        have restSign := sum_map_sign weight rest
        simp only [List.map_cons, List.sum_cons] at totalLower totalUpper
        have restBound : (0 ≤ start → 0 ≤ (rest.map weight).sum) ∧
            (start < 0 → (rest.map weight).sum ≤ 0) :=
          ⟨fun h => restSign.1 fun b m => by have : ¬_ := sign b m; omega,
            fun h => restSign.2 fun b m => by have : ¬_ := sign b m; omega⟩
        obtain ⟨arranged, p, stays⟩ := ih rest (by simpa using length)
          (fun b m => inRange b (List.mem_cons_of_mem a m)) (start + weight a)
          (by have : ¬_ := head; omega) (by have : ¬_ := head; omega) (by omega) (by omega)
        exact ⟨a :: arranged, p.cons a, (staysWithin_cons ..).mpr ⟨⟨lower, upper⟩, stays⟩⟩

/-!
# A decidable test: which arrangements leave a range

{lit}`rangeExit` reads three sums of a list of weights and gives one of three cases. Its law,
{lit}`rangeExit_eq_iff`, says that it gives exactly the case that holds for the arrangements of
the rows, when the start and each weight are in the range. This file has no SQL types.
-/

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

/-! Sufficient bounds for SUM over mixed numeric cells. INTEGER affinity can retain REAL
values, so the safe-sum laws include them as well as integers and NULLs. -/

/-- For every approximate state with no overflow flag and every value, adding the value
keeps the state approximate without overflow. Proof sketch: inspect the converted input;
integer and double addition preserve these two flags. -/
theorem SumState.add_approximate_safe (state : SumState) (value : Value)
    (approximate : state.approximate = true) (safe : state.overflow = false) :
    (state.add value).approximate = true ∧ (state.add value).overflow = false := by
  unfold SumState.add
  cases value.sumInput? with
  | none => exact ⟨approximate, safe⟩
  | some input =>
    cases input with
    | integer n =>
      simp only [approximate, SumState.addInteger, SumState.addDouble]
      split <;> simp [safe]
    | double f => simp [approximate, SumState.addDouble]

/-- For every list of values and approximate state without overflow, adding every value
keeps the overflow flag false. Proof sketch: induction using
{name}`SumState.add_approximate_safe`. -/
theorem sumFold_approximate_safe (values : List Value) : ∀ state : SumState,
    state.approximate = true → state.overflow = false →
      (values.foldl SumState.add state).overflow = false := by
  induction values with
  | nil => intro state _ safe; exact safe
  | cons head tail ih =>
    intro state approximate safe
    have next := SumState.add_approximate_safe state head approximate safe
    exact ih _ next.1 next.2

/-- For every list containing only NULLs, integers and reals, and every exact state
without overflow, if each prefix sum of its integer cells added to the starting sum fits
in 64 bits, the final state has no overflow flag. This sufficient condition also bounds
integers after the first real, although they cannot cause integer overflow.
Proof sketch: NULLs leave the state, integers stay exact while their sums fit, and the
first real starts an approximate state that remains safe. -/
theorem sumFold_numeric_safe (values : List Value)
    (numeric : ∀ value ∈ values, value = .null ∨ (∃ n, value = .integer n) ∨ (∃ r, value = .real r)) :
    ∀ state : SumState, state.approximate = false → state.overflow = false →
      (∀ k, fitsInt64Range (state.integerSum + ((integerCells values).take k).sum) = true) →
      (values.foldl SumState.add state).overflow = false := by
  induction values with
  | nil => intro state _ safe _; exact safe
  | cons head tail ih =>
    intro state exact safe fits
    have later : ∀ value ∈ tail, value = .null ∨ (∃ n, value = .integer n) ∨ (∃ r, value = .real r) :=
      fun value member => numeric value (List.mem_cons_of_mem _ member)
    rcases numeric head (List.mem_cons_self ..) with null | ⟨n, integer⟩ | ⟨r, real⟩
    · subst null
      simpa [SumState.add, Value.sumInput?] using ih later state exact safe (by simpa [integerCells] using fits)
    · subst integer
      have first : fitsInt64Range (state.integerSum + n) = true := by simpa [integerCells] using fits 1
      rw [List.foldl_cons, SumState.add_integer_exact state n exact first]
      apply ih later { state with count := state.count + 1, integerSum := state.integerSum + n } exact safe
      intro k
      simpa [integerCells, Int.add_assoc] using fits (k+1)
    · subst real
      apply sumFold_approximate_safe tail (state.add (.real r))
      · simp [SumState.add, Value.sumInput?, exact, SumState.startApproximate, SumState.addDouble]
        split <;> rfl
      · simp [SumState.add, Value.sumInput?, exact, SumState.startApproximate, SumState.addDouble]
        split <;> exact safe

/-- For every list of integers and bound, if each integer is between the negative and
positive bound, their sum is between the negative and positive list length times that
bound. The empty list satisfies the result for any bound. Proof sketch: induction adds
the head bounds to the bounds for the remaining sum. -/
theorem integer_sum_bound (values : List Int) (bound : Int)
    (bounded : ∀ value ∈ values, -bound ≤ value ∧ value ≤ bound) :
    -(values.length : Int) * bound ≤ values.sum ∧ values.sum ≤ (values.length : Int) * bound := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    have headBound := bounded head (by simp)
    have tailBound := ih (fun value member => bounded value (by simp [member]))
    simp only [List.length_cons, List.sum_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.one_mul, Int.neg_add, Int.neg_mul] at *
    omega

/-- For every list of NULLs, integers and reals and nonnegative integer bound, if each
integer cell is within that bound and the number of all values times the bound is at
most the largest 64-bit integer, SUM does not give integer overflow. REAL values need no
bound here because approximate summation has no integer overflow error.
Proof sketch: every prefix has at most as many integer cells as the full value list,
so {name}`integer_sum_bound` keeps its sum within 64 bits; {name}`sumFold_numeric_safe`
then leaves no overflow flag. -/
theorem sumOf_no_overflow_of_bound (values : List Value) (bound : Int)
    (nonnegative : 0 ≤ bound)
    (numeric : ∀ value ∈ values, value = .null ∨ (∃ n, value = .integer n) ∨ (∃ r, value = .real r))
    (bounded : ∀ n ∈ integerCells values, -bound ≤ n ∧ n ≤ bound)
    (size : (values.length : Int) * bound ≤ 9223372036854775807) :
    (sumOf values).sumValue.isNone = false := by
  have prefixes : ∀ k, fitsInt64Range (((integerCells values).take k).sum) = true := by
    intro k
    have sumBound := integer_sum_bound ((integerCells values).take k) bound
      (fun n member => bounded n (List.mem_of_mem_take member))
    have lengthBound : (((integerCells values).take k).length : Int) ≤ (values.length : Int) := by
      exact Int.ofNat_le.mpr (Nat.le_trans (by simp only [List.length_take]; exact Nat.min_le_right _ _) (List.length_filterMap_le ..))
    have multBound := Int.mul_le_mul_of_nonneg_right lengthBound nonnegative
    apply fitsInt64Range_of_bounds
    simp only [Int.neg_mul] at sumBound
    omega
  have safe := sumFold_numeric_safe values numeric {} rfl rfl (by simpa using prefixes)
  apply Bool.eq_false_iff.mpr
  intro fails
  have overflow := (SumState.sumValue_isNone_iff _).mp fails |>.2.2
  simp only [sumOf] at overflow
  simp [safe] at overflow
end Belay.Sqlite.Model
