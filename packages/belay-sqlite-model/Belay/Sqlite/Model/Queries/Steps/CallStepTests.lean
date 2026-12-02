import Belay.Sqlite.Model.Queries.Steps.CallStepExtrema
import Belay.Sqlite.Model.Queries.Evaluation.SumOrderValues

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The law and the certainty test of an aggregate call

The step of each call has the results of the step of its form ({lit}`CallSteps.lean`,
{lit}`CallStepExtrema.lean`), so its law and its certainty test come from that step
({name}`Certificates.Step.lawful_of_sameResults`,
{name}`Certificates.CertaintyTest.ofSameResults`). The certainty test ({lit}`callTest`) is true
for {lit}`count(*)` and {lit}`count(x)`; for {lit}`min` and {lit}`max`, it is true when the
extremum class has one member ({name}`extremumCertain`); for {lit}`sum`, {lit}`avg` and
{lit}`total`, it is also true when each operand value is NULL or converts to an integer and no
order of the values leaves the 64-bit range ({name}`sumStateCertain`); for each call that reads the
order, it is true when the values that the call reads are equal on all rows that it reads, so
that each arrangement gives the same list of values. The rows that a call skips are not compared:
a NULL operand of {lit}`sum`, {lit}`avg`, {lit}`total` and {lit}`group_concat`, and a NULL label of
{lit}`json_group_object`. The tests are conservative: for example, a
{lit}`total` over the REAL values {lit}`0.1, 0.2, 0.3` is not certain, because the model has no
law of the addition of doubles.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context and call: the step of the call is lawful. Proof sketch: the step of the form
of the call is lawful ({name}`orderFreeStep_lawful`, {name}`minStep_lawful`,
{name}`maxStep_lawful`, {name}`arrangedStep_lawful`), and the step of the call has its results
({name}`sameResults_orderFree`, {name}`sameResults_min`, {name}`sameResults_max`,
{name}`sameResults_arranged`). -/
theorem callStep_lawful (context : EvalContext) (call : Aggregate) :
    (callStep context call).Lawful := by
  have ordered : ∀ c, (∀ bag, callMeaning context c bag =
        (arrangedStep fun rows => c.eval context rows).meaning bag) →
      (∀ rows (choice : CallChoice), c.eval context rows choice = c.eval context
        (choice.arrange rows)) → (callStep context c).Lawful := fun c m r =>
    Step.lawful_of_sameResults (arrangedStep_lawful _) (sameResults_arranged context c m r)
  cases call
  case countRows => exact Step.lawful_of_sameResults (orderFreeStep_lawful _
    fun _ _ => Aggregate.countRows_perm _) (sameResults_orderFree context _ (fun _ => rfl)
      (fun _ _ => rfl) fun _ _ => Aggregate.countRows_perm _)
  case count => exact Step.lawful_of_sameResults (orderFreeStep_lawful _
    fun _ _ => Aggregate.count_perm _ _) (sameResults_orderFree context _ (fun _ => rfl)
      (fun _ _ => rfl) fun _ _ => Aggregate.count_perm _ _)
  case min => exact Step.lawful_of_sameResults (minStep_lawful ..) (sameResults_min ..)
  case max => exact Step.lawful_of_sameResults (maxStep_lawful ..) (sameResults_max ..)
  all_goals exact ordered _ (fun _ => rfl) fun _ _ => rfl

/-- The certainty test of a call of the second form whose value is {lit}`finish` of the items
{lit}`item` of its rows, and that skips each item for which {lit}`keep` is false: true when the
items that the call keeps are equal on all rows of the group. The premise {lit}`value` gives the
value of the call, and the premise {lit}`skips` says that {lit}`finish` gives the same value
without the items that it skips. Use {lean}`fun (_ : Value) => true` for {lit}`keep` when the call
reads each row. It is {name}`CertaintyTest.arrangedBy` with the kept items as keys, carried over
by {name}`sameResults_arranged`. -/
def arrangedCallTest (context : EvalContext) (call : Aggregate)
    (meaning : ∀ bag, callMeaning context call bag =
      (arrangedStep fun rows => call.eval context rows).meaning bag)
    (runs : ∀ rows (choice : CallChoice),
      call.eval context rows choice = call.eval context (choice.arrange rows))
    {K : Type} [BEq K] [LawfulBEq K] (item : List Value → K) (keep : K → Bool)
    (finish : List K → Value) (value : ∀ rows, call.eval context rows = finish (rows.map item))
    (skips : ∀ items, finish (items.filter keep) = finish items) :
    CertaintyTest (callStep context call) :=
  have kept : ∀ rows : List (List Value),
      rows.filterMap (fun row => Option.guard keep (item row)) = (rows.map item).filter keep :=
    fun rows => by rw [← List.filterMap_eq_filter, List.filterMap_map]; rfl
  (CertaintyTest.arrangedBy _ (fun row => Option.guard keep (item row)) fun l m same => by
    rw [value, value, ← skips, ← skips (m.map item), ← kept, ← kept, same]).ofSameResults
    (sameResults_arranged context call meaning runs)

/-- The certainty test of a call of the second form from a Boolean test {lit}`certain` of the
rows of the group. The premise {lit}`same` says that on rows on which {lit}`certain` is true, the
call gives the same value on each permutation of the rows. It is
{name}`CertaintyTest.arrangedWhen`, carried over by {name}`sameResults_arranged`. -/
def arrangedCallWhen (context : EvalContext) (call : Aggregate)
    (meaning : ∀ bag, callMeaning context call bag =
      (arrangedStep fun rows => call.eval context rows).meaning bag)
    (runs : ∀ rows (choice : CallChoice),
      call.eval context rows choice = call.eval context (choice.arrange rows))
    (certain : List (List Value) → Bool)
    (same : ∀ l, certain l = true → ∀ m, m.Perm l → call.eval context m = call.eval context l) :
    CertaintyTest (callStep context call) :=
  (CertaintyTest.arrangedWhen _ certain same).ofSameResults
    (sameResults_arranged context call meaning runs)

/-- The certainty test of an aggregate call by its form, for the step {name}`callStep`; its
decision is {name}`callCertain` ({lit}`callTest`):
- {lit}`count(*)` and {lit}`count(x)`: true on each group;
- {lit}`min` and {lit}`max`: true when the extremum class of the operand values has one member
  ({name}`extremumCertain`);
- {lit}`sum`: true when the values of the operand are equal on all rows of the group, or when
  {name}`sumValueCertain` is true on them: each order gives one state, or each order fails and
  gives NULL. Whether the call fails is not part of this test ({name}`Aggregate.fails`);
- {lit}`avg` and {lit}`total`: true when the values of the operand are equal on all rows, or when
  {name}`sumStateCertain` is true on them. Over integers with a REAL among them, the second test
  is false;
- each other call: true when the values that the call reads on each row are equal on all rows
  that it reads. {lit}`group_concat` skips a row with a NULL operand, and
  {lit}`json_group_object` skips a row with a NULL label; {lit}`json_group_array` reads each row.
  The test of equal values of {lit}`sum`, {lit}`avg` and {lit}`total` also skips a NULL operand. -/
def callTestCases (context : EvalContext) :
    (call : Aggregate) → CertaintyTest (callStep context call)
  | .countRows => (CertaintyTest.det ..).ofSameResults (sameResults_orderFree context _
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => Aggregate.countRows_perm _)
  | .count _ => (CertaintyTest.det ..).ofSameResults (sameResults_orderFree context _
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => Aggregate.count_perm _ _)
  | .min operand collation =>
    ((CertaintyTest.extremumStep collation.compare).through
      (fun rows : List (List Value) => rows.map (operand.eval context)) Bag.ofList
      (Bag.map (operand.eval context))).ofSameResults (sameResults_min ..)
  | .max operand collation =>
    haveI : Std.TransCmp fun a b => collation.compare b a := Std.TransCmp.opposite
    ((CertaintyTest.extremumStep fun a b => collation.compare b a).through
      (fun rows : List (List Value) => rows.map (operand.eval context)) Bag.ofList
      (Bag.map (operand.eval context))).ofSameResults (sameResults_max ..)
  | .sum operand => (arrangedCallTest context (.sum operand) (fun _ => rfl) (fun _ _ => rfl)
    (operand.eval context) (!·.isNull) (fun values => ((sumOf values).sumValue).getD .null)
    (fun _ => rfl) fun values => by rw [sumOf, sumOf, foldl_add_filter_notNull]).or
    (arrangedCallWhen context _ (fun _ => rfl) (fun _ _ => rfl)
      (fun rows => sumValueCertain (rows.map (operand.eval context)))
      fun _ certain => Aggregate.sum_perm_of_certain context operand certain)
  | .avg operand => (arrangedCallTest context (.avg operand) (fun _ => rfl) (fun _ _ => rfl)
    (operand.eval context) (!·.isNull) (fun values => (sumOf values).averageValue)
    (fun _ => rfl) fun values => by rw [sumOf, sumOf, foldl_add_filter_notNull]).or
    (arrangedCallWhen context _ (fun _ => rfl) (fun _ _ => rfl)
      (fun rows => sumStateCertain (rows.map (operand.eval context)))
      fun _ certain m p => (Aggregate.avg_total_perm_of_certain context operand certain m p).1)
  | .total operand => (arrangedCallTest context (.total operand) (fun _ => rfl) (fun _ _ => rfl)
    (operand.eval context) (!·.isNull) (fun values => (sumOf values).totalValue)
    (fun _ => rfl) fun values => by rw [sumOf, sumOf, foldl_add_filter_notNull]).or
    (arrangedCallWhen context _ (fun _ => rfl) (fun _ _ => rfl)
      (fun rows => sumStateCertain (rows.map (operand.eval context)))
      fun _ certain m p => (Aggregate.avg_total_perm_of_certain context operand certain m p).2)
  | .jsonGroupArray operand binary => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (fun row => (operand.eval context row, operand.givesJson context row)) (fun _ => true)
    (fun items => Json.groupOutput binary (Json.groupArray items)) (fun _ => rfl)
    fun items => by rw [List.filter_eq_self.mpr fun _ _ => rfl]
  | .jsonGroupObject label value binary => arrangedCallTest context _ (fun _ => rfl)
    (fun _ _ => rfl)
    (fun row => (label.eval context row, value.eval context row, value.givesJson context row))
    (fun item => (Json.valueText item.1).isSome)
    (fun items => Json.groupOutput binary (Json.groupObject items)) (fun _ => rfl)
    fun items => by rw [Json.groupObject, Json.groupObject, Json.groupMembers_filter]
  | .groupConcat operand separator => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (fun row => (operand.eval context row, separator.map (·.eval context row)))
    (fun item => !item.1.isNull) groupConcatValue (fun _ => rfl)
    fun items => by rw [groupConcatValue, groupConcatValue, concatRows_filter]

/-- The certainty test of an aggregate call, for the step {name}`callStep`: the test of its form
({name}`callTestCases`), whose decision is {name}`callCertain`. -/
def callTest (context : EvalContext) (call : Aggregate) : CertaintyTest (callStep context call) :=
  (callTestCases context call).withTest (callCertain context call) fun _ => by cases call <;> rfl

/-- For each context, operand and list of rows: the certainty test of {lit}`count(x)` is true on
the rows, and so is the test of {lit}`count(*)`. Proof sketch: both tests are the test of a step
that does not choose ({name}`Certificates.CertaintyTest.det`), which is true by reduction. -/
theorem callTest_count (context : EvalContext) (operand : Expr) (rows : List (List Value)) :
    (callTest context (.count operand)).test rows = true ∧
      (callTest context .countRows).test rows = true := ⟨rfl, rfl⟩

/-- For each context, call and list of rows on which the certainty test of the call is true: the
meaning of the call on the bag of the rows permits exactly the value that
{name}`Aggregate.eval` gives on the rows with the default choice. Proof sketch:
{name}`Certificates.CertaintyTest.meaning_eq_sample` and {name}`callStep_sample`. -/
theorem callStep_meaning_of_test (context : EvalContext) (call : Aggregate)
    {rows : List (List Value)} (certain : (callTest context call).test rows = true) :
    (callStep context call).meaning (Bag.ofList rows) = pure (call.eval context rows) :=
  (callTest context call).meaning_eq_sample (callStep_lawful context call) certain

end Belay.Sqlite.Model.Resolved
