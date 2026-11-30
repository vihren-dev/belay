import Belay.Sqlite.Model.Queries.Steps.CallStepExtrema

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The law and the certainty test of an aggregate call

The step of each call has the results of the step of its form ({lit}`CallSteps.lean`,
{lit}`CallStepExtrema.lean`), so its law and its certainty test come from that step
({name}`Certificates.Step.lawful_of_sameResults`,
{name}`Certificates.CertaintyTest.ofSameResults`). The certainty test ({lit}`callTest`) is true
for {lit}`count(*)` and {lit}`count(x)`; for {lit}`min` and {lit}`max`, it is true when the
extremum class has one member ({name}`extremumCertain`); for each other call, it is true when
the values that the call reads are equal on all rows of the group, so that each arrangement
gives the same list of values. The last test is conservative.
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

/-- The certainty test of a call of the second form: true when the keys {lit}`key` of all rows of
the group are equal. The premise {lit}`factors` says that two lists of rows with equal lists of
keys give the same value of the call. It is {name}`CertaintyTest.arrangedBy`, carried over by
{name}`sameResults_arranged`. -/
def arrangedCallTest (context : EvalContext) (call : Aggregate)
    (meaning : ∀ bag, callMeaning context call bag =
      (arrangedStep fun rows => call.eval context rows).meaning bag)
    (runs : ∀ rows (choice : CallChoice),
      call.eval context rows choice = call.eval context (choice.arrange rows))
    {K : Type} [BEq K] [LawfulBEq K] (key : List Value → K)
    (factors : ∀ l m : List (List Value), l.map key = m.map key →
      call.eval context l = call.eval context m) : CertaintyTest (callStep context call) :=
  (CertaintyTest.arrangedBy _ key factors).ofSameResults
    (sameResults_arranged context call meaning runs)

/-- The certainty test of an aggregate call, for the step {name}`callStep`:
- {lit}`count(*)` and {lit}`count(x)`: true on each group;
- {lit}`min` and {lit}`max`: true when the extremum class of the operand values has one member
  ({name}`extremumCertain`);
- each other call: true when the values that the call reads on each row are equal on all rows of
  the group. -/
def callTest (context : EvalContext) : (call : Aggregate) → CertaintyTest (callStep context call)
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
  | .sum operand => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (operand.eval context) fun _ _ h =>
      congrArg (fun values => ((sumOf values).sumValue).getD .null) h
  | .avg operand => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (operand.eval context) fun _ _ h => congrArg (fun values => (sumOf values).averageValue) h
  | .total operand => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (operand.eval context) fun _ _ h => congrArg (fun values => (sumOf values).totalValue) h
  | .jsonGroupArray operand binary => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (fun row => (operand.eval context row, operand.givesJson context row)) fun _ _ h =>
      congrArg (fun items => Json.groupOutput binary (Json.groupArray items)) h
  | .jsonGroupObject label value binary => arrangedCallTest context _ (fun _ => rfl)
    (fun _ _ => rfl)
    (fun row => (label.eval context row, value.eval context row, value.givesJson context row))
    fun _ _ h => congrArg (fun items => Json.groupOutput binary (Json.groupObject items)) h
  | .groupConcat operand separator => arrangedCallTest context _ (fun _ => rfl) (fun _ _ => rfl)
    (fun row => (operand.eval context row, separator.map (·.eval context row))) fun _ _ h =>
      congrArg groupConcatValue h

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
