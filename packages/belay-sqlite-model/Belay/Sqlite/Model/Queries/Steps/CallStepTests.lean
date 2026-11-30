import Belay.Sqlite.Model.Queries.Steps.CallSteps

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The valid selections and the certainty test of an aggregate call

A selection with an arrangement that is a permutation of the group and without a member is valid
for each call: it is the choice of the present evaluator over that arrangement. The certainty test
of a call ({lit}`callTest`) is true for {lit}`count(*)` and {lit}`count(x)`; for {lit}`min` and
{lit}`max`, it is true when the extremum class has one member ({name}`extremumCertain`); for each
other call, it is true when the values that the call reads are equal on all rows of the group, so
that each arrangement gives the same list of values. The last test is conservative.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each list of rows and selection whose arrangement, if it has one, is a permutation of the
rows: the arrangement of the selection ({name}`CallSelection.rowsOr`) is a permutation of the
rows. Proof sketch: without an arrangement, the rows are a permutation of themselves; with one,
the premise gives the permutation ({name}`List.isPerm_iff`). -/
theorem CallSelection.rowsOr_perm {rows : List (List Value)} {selection : CallSelection}
    (arranged : selection.1.all (·.isPerm rows) = true) : (selection.rowsOr rows).Perm rows := by
  unfold CallSelection.rowsOr
  cases e : selection.1 with
  | none => exact .refl rows
  | some l => exact List.isPerm_iff.mp (by simpa [e] using arranged)

/-- For each context, call, list of rows and selection such that
- the arrangement of the selection, if it has one, is a permutation of the rows, and
- the selection has no member:

the selection is valid for the step of the call on the rows. Proof sketch: a step of the first
form permits each choice; a step of the second form needs a permutation; for {lit}`min` and
{lit}`max`, the value on a permutation is in the extremum class ({name}`minStep_valid_arranged`). -/
theorem callStep_valid_of_arranged (context : EvalContext) (call : Aggregate)
    {rows : List (List Value)} {selection : CallSelection}
    (arranged : selection.1.all (·.isPerm rows) = true) (noMember : selection.2 = none) :
    (callStep context call).valid rows selection = true := by
  have p := CallSelection.rowsOr_perm arranged
  have ordered : ∀ c, (arrangedCall context c).valid rows selection = true := fun _ =>
    List.isPerm_iff.mpr p
  cases call
  case countRows | count => rfl
  case min =>
    change (minStep ..).valid rows (selection.2.getD _) = true
    rw [noMember]
    exact minStep_valid_arranged _ _ _ p
  case max =>
    change (maxStep ..).valid rows (selection.2.getD _) = true
    rw [noMember]
    exact maxStep_valid_arranged _ _ _ p
  all_goals exact ordered _

/-- The certainty test of a call of the second form whose value is {lit}`outer` of the keys of its
rows: {name}`CertaintyTest.arrangedBy` with the selections. -/
def arrangedCallTest (context : EvalContext) (call : Aggregate) {K : Type} [BEq K] [LawfulBEq K]
    (key : List Value → K) (factors : ∀ l m : List (List Value), l.map key = m.map key →
      call.eval context l = call.eval context m) : CertaintyTest (arrangedCall context call) :=
  (CertaintyTest.arrangedBy _ key factors).transport _ _

/-- The certainty test of a call of the first form: true on each group. -/
def orderFreeCallTest (context : EvalContext) (call : Aggregate) :
    CertaintyTest (orderFreeCall context call) :=
  (CertaintyTest.det ..).transport _ _

/-- The certainty test {lit}`test` of the step of an extremum class, for the call with the
selections. -/
def memberCallTest (context : EvalContext) (call : Aggregate)
    {step : Step (List (List Value)) Value Value (Bag (List Value)) Value}
    (test : CertaintyTest step) : CertaintyTest (memberCall context call step) :=
  test.transport _ _

/-- The certainty test of an aggregate call, for the step {name}`callStep`:
- {lit}`count(*)` and {lit}`count(x)`: true on each group;
- {lit}`min` and {lit}`max`: true when the extremum class of the operand values has one member
  ({name}`extremumCertain`);
- each other call: true when the values that the call reads on each row are equal on all rows of
  the group. -/
def callTest (context : EvalContext) : (call : Aggregate) → CertaintyTest (callStep context call)
  | .countRows => orderFreeCallTest context _
  | .count _ => orderFreeCallTest context _
  | .min operand collation => memberCallTest context _
    ((CertaintyTest.extremumStep collation.compare).through
      (fun rows : List (List Value) => rows.map (operand.eval context)) Bag.ofList
      (Bag.map (operand.eval context)))
  | .max operand collation =>
    haveI : Std.TransCmp fun a b => collation.compare b a := Std.TransCmp.opposite
    memberCallTest context _ ((CertaintyTest.extremumStep fun a b => collation.compare b a).through
      (fun rows : List (List Value) => rows.map (operand.eval context)) Bag.ofList
      (Bag.map (operand.eval context)))
  | .sum operand => arrangedCallTest context _ (operand.eval context) fun _ _ h =>
    congrArg (fun values => ((sumOf values).sumValue).getD .null) h
  | .avg operand => arrangedCallTest context _ (operand.eval context) fun _ _ h =>
    congrArg (fun values => (sumOf values).averageValue) h
  | .total operand => arrangedCallTest context _ (operand.eval context) fun _ _ h =>
    congrArg (fun values => (sumOf values).totalValue) h
  | .jsonGroupArray operand binary => arrangedCallTest context _
    (fun row => (operand.eval context row, operand.givesJson context row)) fun _ _ h =>
      congrArg (fun items => Json.groupOutput binary (Json.groupArray items)) h
  | .jsonGroupObject label value binary => arrangedCallTest context _
    (fun row => (label.eval context row, value.eval context row, value.givesJson context row))
    fun _ _ h => congrArg (fun items => Json.groupOutput binary (Json.groupObject items)) h
  | .groupConcat operand separator => arrangedCallTest context _
    (fun row => (operand.eval context row, separator.map (·.eval context row))) fun _ _ h =>
      congrArg groupConcatValue h

/-- For each context and operand: the certainty test of {lit}`count(x)` is true on each group, and
so is the test of {lit}`count(*)`. Proof sketch: both tests are the test of a step that does
not choose ({name}`Certificates.CertaintyTest.det`), which is true by reduction. -/
theorem callTest_count (context : EvalContext) (operand : Expr) (rows : List (List Value)) :
    (callTest context (.count operand)).test rows = true ∧
      (callTest context .countRows).test rows = true := ⟨rfl, rfl⟩

/-- For each context, call and list of rows on which the certainty test of the call is true: the
meaning of the call on the bag of the rows permits exactly the value that
{name}`Aggregate.eval` gives on the rows. Proof sketch:
{name}`Certificates.CertaintyTest.meaning_eq_sample` and {name}`callStep_sample`. -/
theorem callStep_meaning_of_test (context : EvalContext) (call : Aggregate)
    {rows : List (List Value)} (certain : (callTest context call).test rows = true) :
    (callStep context call).meaning (Bag.ofList rows) = pure (call.eval context rows) := by
  have := (callTest context call).meaning_eq_sample (callStep_lawful context call) certain
  rw [callStep_form] at this
  rw [this, ← callStep_sample]
  cases call <;> rfl

end Belay.Sqlite.Model.Resolved
