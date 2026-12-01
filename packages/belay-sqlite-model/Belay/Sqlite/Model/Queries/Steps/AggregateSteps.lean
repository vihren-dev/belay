import Belay.Sqlite.Model.Queries.Steps.ExtremumClassLaws
import Belay.Sqlite.Model.Queries.Evaluation.QueryEval
import Belay.Sqlite.Model.Certificates.Arrange
import Belay.Sqlite.Model.Bags.Choice
import Belay.Sqlite.Model.Certificates.Through
import Belay.Sqlite.Model.Certificates.CertaintyParts

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The three forms of an aggregate step

The step of an aggregate call reads the rows of its group. It has one of three forms:
- a function of the bag ({lit}`orderFreeStep`), when the list function gives the same value on
  each permutation of the group; {lit}`count(*)` and {lit}`count(x)` have this form;
- the list function over an arrangement that the certificate chooses ({lit}`arrangedStep`), for
  each call whose value can read the order: {lit}`group_concat`, {lit}`string_agg`, the JSON group
  aggregates, and {lit}`sum`, {lit}`total` and {lit}`avg`, whose doubles the model cannot reason
  about;
- the extremum class with a member that the certificate chooses ({lit}`minStep`,
  {lit}`maxStep`), for {lit}`min` and {lit}`max`.

The first two forms have the same meaning, {name}`Bags.Bag.aggregate` of the list function. The
choice of the form changes the proofs and the certainty test, not the meaning.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

variable {α β : Type}

/-- The step of a list function {lit}`f` that does not read the order of its list, as a function of
the bag: its meaning is {name}`Bag.aggregate` of {lit}`f`, which has one result when {lit}`f`
gives the same value on each permutation ({name}`Bag.aggregate_of_perm`). -/
def orderFreeStep (f : List α → β) : Step (List α) Unit β (Bag α) β :=
  Step.det Bag.ofList id (Bag.aggregate f) f

/-- For each list function {lit}`f` that gives the same value on each two lists that are
permutations of each other: {name}`orderFreeStep` of {lit}`f` is lawful. Proof sketch:
{name}`Certificates.Step.lawful_det` and {name}`Bag.aggregate_of_perm`. -/
theorem orderFreeStep_lawful (f : List α → β) (h : ∀ l m, l.Perm m → f l = f m) :
    (orderFreeStep f).Lawful :=
  (Step.lawful_det ..).mpr fun l => Bag.aggregate_of_perm f h (Bag.ofList l)

/-- The step of a list function {lit}`f` over an arrangement of its list that the choice gives:
{name}`Certificates.Step.arrange` with its run mapped by {lit}`f`. Its meaning is
{name}`Bag.aggregate` of {lit}`f`, and the default arrangement is the list as it is. -/
def arrangedStep [BEq α] (f : List α → β) : Step (List α) (List α) β (Bag α) β :=
  Step.arrange.mapOut f id f

/-- For each row type whose Boolean equality agrees with equality and each list function
{lit}`f`: {name}`arrangedStep` of {lit}`f` is lawful. Proof sketch:
{name}`Certificates.Step.lawful_mapOut` of {name}`Certificates.Step.lawful_arrange`. -/
theorem arrangedStep_lawful [BEq α] [LawfulBEq α] (f : List α → β) : (arrangedStep f).Lawful :=
  Step.lawful_mapOut Step.lawful_arrange fun _ => rfl

/-- The certainty test of {name}`arrangedStep` of {lit}`f` from a Boolean test {lit}`certain` of
the list, with the premise {lit}`same`: on each list on which {lit}`certain` is true, {lit}`f`
gives the same value on each permutation of the list as on the list. -/
def CertaintyTest.arrangedWhen [BEq α] [LawfulBEq α] (f : List α → β) (certain : List α → Bool)
    (same : ∀ l, certain l = true → ∀ m, m.Perm l → f m = f l) :
    CertaintyTest (arrangedStep f) where
  test := certain
  same_result l ht c₁ c₂ v₁ v₂ := by
    change f c₁ = f c₂
    exact (same l ht c₁ (List.isPerm_iff.mp v₁)).trans (same l ht c₂ (List.isPerm_iff.mp v₂)).symm

/-- The certainty test of {name}`arrangedStep` of {lit}`f`, for a list function that reads only the
list of the keys of its rows: true when the keys of all rows are equal. Then each arrangement has
the same list of keys, so the same value. It is conservative: it is false on rows with different
keys also when each arrangement gives the same value, for example {lit}`sum` over the integers
{lit}`1` and {lit}`2`. -/
def CertaintyTest.arrangedBy [BEq α] [LawfulBEq α] {K : Type} [BEq K] [LawfulBEq K]
    (f : List α → β) (key : α → K) (factors : ∀ l m, l.map key = m.map key → f l = f m) :
    CertaintyTest (arrangedStep f) where
  test l := Step.allEqual (l.map key)
  same_result l ht c₁ c₂ v₁ v₂ := by
    change f c₁ = f c₂
    have p₁ := (List.isPerm_iff.mp v₁).map key
    have p₂ := (List.isPerm_iff.mp v₂).map key
    exact factors _ _ ((Step.eq_of_perm_of_allEqual ht p₁).trans
      (Step.eq_of_perm_of_allEqual ht p₂).symm)

/-- For each context and two lists of rows that are permutations of each other: {lit}`count(*)`
gives the same value on both. Proof sketch: the value is the length, and permutations have the
same length. -/
theorem Aggregate.countRows_perm (context : EvalContext) {l m : List (List Value)}
    (p : l.Perm m) : Aggregate.countRows.eval context l = Aggregate.countRows.eval context m := by
  change Value.integer l.length = Value.integer m.length
  rw [p.length_eq]

/-- For each context, operand and two lists of rows that are permutations of each other:
{lit}`count(x)` gives the same value on both. Proof sketch: the value is the length of the rows
on which the operand is not NULL; the filter of a permutation is a permutation of the filter,
so the lengths are equal. -/
theorem Aggregate.count_perm (context : EvalContext) (operand : Expr) {l m : List (List Value)}
    (p : l.Perm m) : (Aggregate.count operand).eval context l =
      (Aggregate.count operand).eval context m := by
  change Value.integer (l.filter _).length = Value.integer (m.filter _).length
  rw [(p.filter _).length_eq]

/-- The step of {lit}`min(x)` under a collation: the step of the extremum class
({name}`extremumStep`) under the comparison of the collation, through the values of the operand
on the rows of the group. -/
def minStep (context : EvalContext) (operand : Expr) (collation : Collation) :
    Step (List (List Value)) Value Value (Bag (List Value)) Value :=
  (extremumStep collation.compare).through (fun rows => rows.map (operand.eval context))
    Bag.ofList (Bag.map (operand.eval context))

/-- The step of {lit}`max(x)` under a collation: as {name}`minStep`, with the opposite comparison
of the collation. -/
def maxStep (context : EvalContext) (operand : Expr) (collation : Collation) :
    Step (List (List Value)) Value Value (Bag (List Value)) Value :=
  (extremumStep fun a b => collation.compare b a).through
    (fun rows => rows.map (operand.eval context)) Bag.ofList (Bag.map (operand.eval context))

/-- For each context, operand and collation: {name}`minStep` is lawful. Proof sketch:
{name}`extremumStep_lawful` through the map of the operand ({name}`Bag.map_ofList`). -/
theorem minStep_lawful (context : EvalContext) (operand : Expr) (collation : Collation) :
    (minStep context operand collation).Lawful :=
  Step.lawful_through (extremumStep_lawful _) fun _ => Bag.map_ofList _ _

/-- For each context, operand and collation: {name}`maxStep` is lawful. Proof sketch: as
{name}`minStep_lawful`; the opposite of an oriented, transitive comparison is
oriented and transitive. -/
theorem maxStep_lawful (context : EvalContext) (operand : Expr) (collation : Collation) :
    (maxStep context operand collation).Lawful :=
  haveI : Std.TransCmp fun a b => collation.compare b a := Std.TransCmp.opposite
  Step.lawful_through (extremumStep_lawful _) fun _ => Bag.map_ofList _ _

/-- For each collation: the test {lit}`compare b a == .lt` of the opposite comparison is the test
{lit}`compare a b == .gt` of {lit}`max`. Proof sketch: orientation turns {lit}`compare b a` into
the swap of {lit}`compare a b`, and the swap is {lean}`Ordering.lt` exactly when the comparison
is {lean}`Ordering.gt`. -/
theorem opposite_lt_eq_gt (collation : Collation) :
    (fun a b => collation.compare b a == .lt) = fun a b => collation.compare a b == .gt := by
  funext a b
  rw [Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := b) (b := a)]
  cases collation.compare a b <;> rfl

/-- For each context, operand, collation and list of rows: the sample of {name}`minStep` is the
value of {lit}`min` that {name}`Aggregate.eval` gives on the rows. Proof sketch: both are the
{name}`extremum` of the operand values under the test of the collation, by reduction. -/
theorem minStep_sample (context : EvalContext) (operand : Expr) (collation : Collation)
    (rows : List (List Value)) :
    (minStep context operand collation).sample rows =
      (Aggregate.min operand collation).eval context rows := rfl

/-- For each context, operand, collation and list of rows: the sample of {name}`maxStep` is the
value of {lit}`max` that {name}`Aggregate.eval` gives on the rows. Proof sketch: both are the
{name}`extremum` of the operand values; the test of the opposite comparison is the test of
{lit}`max` ({name}`opposite_lt_eq_gt`). -/
theorem maxStep_sample (context : EvalContext) (operand : Expr) (collation : Collation)
    (rows : List (List Value)) :
    (maxStep context operand collation).sample rows =
      (Aggregate.max operand collation).eval context rows := by
  change extremum _ _ = CallChoice.pick {} (extremum _ _)
  rw [opposite_lt_eq_gt]
  rfl

/-- For each context, operand, collation and two lists of rows of which {lit}`arranged` is a
permutation of {lit}`rows`: the value of {lit}`min` on {lit}`arranged` is a valid member for the
step of {lit}`min` on {lit}`rows`. Proof sketch: {name}`extremum_perm_inExtremumClass`. -/
theorem minStep_valid_arranged (context : EvalContext) (operand : Expr) (collation : Collation)
    {arranged rows : List (List Value)} (p : arranged.Perm rows) :
    (minStep context operand collation).valid rows
      ((Aggregate.min operand collation).eval context arranged) = true :=
  extremum_perm_inExtremumClass _ (p.map _)

/-- For each context, operand, collation and two lists of rows of which {lit}`arranged` is a
permutation of {lit}`rows`: the value of {lit}`max` on {lit}`arranged` is a valid member for the
step of {lit}`max` on {lit}`rows`. Proof sketch: as {name}`minStep_valid_arranged`. -/
theorem maxStep_valid_arranged (context : EvalContext) (operand : Expr) (collation : Collation)
    {arranged rows : List (List Value)} (p : arranged.Perm rows) :
    (maxStep context operand collation).valid rows
      ((Aggregate.max operand collation).eval context arranged) = true := by
  haveI : Std.TransCmp fun a b => collation.compare b a := Std.TransCmp.opposite
  change inExtremumClass _ _ (extremum _ _) = true
  rw [← opposite_lt_eq_gt]
  exact extremum_perm_inExtremumClass _ (p.map _)

end Belay.Sqlite.Model.Resolved
