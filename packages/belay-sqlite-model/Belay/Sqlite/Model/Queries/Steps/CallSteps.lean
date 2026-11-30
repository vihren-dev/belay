import Belay.Sqlite.Model.Queries.Steps.AggregateSteps
import Belay.Sqlite.Model.Certificates.Transport

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The step of an aggregate call, with one type of choice

{lit}`callStep context call` gives the step of each aggregate call, in its form
({lit}`AggregateSteps.lean`), with one type of choice for all calls: {lit}`CallSelection`, an
optional arrangement of the rows of the group and an optional member of the extremum class. So the
steps of the calls of a group can go into one {name}`Certificates.Step.all`. Each part that is
{lean}`(none : Option Value)` stands for the default, and the default choice is
{lean}`((none, none) : Option (List (List Value)) × Option Value)`. A call reads only the parts of
its form: a step of the first form reads none, a step of the second form reads the arrangement,
and {lit}`min` and {lit}`max` read the member and, without one, the extremum of the arrangement.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The choice of one aggregate call over the rows of its group: an optional arrangement of the
rows (P4), and an optional member of the extremum class of {lit}`min` or {lit}`max` (P5). Each
{lit}`none` stands for the default: the rows as they are, and the extremum of the arrangement. -/
abbrev CallSelection := Option (List (List Value)) × Option Value

/-- The arrangement of a selection for the rows {lit}`rows`; {lit}`rows` without one. -/
def CallSelection.rowsOr (selection : CallSelection) (rows : List (List Value)) :
    List (List Value) :=
  selection.1.getD rows

/-- The selection of an arrangement: {lit}`(none, none)` for the rows as they are, so that the
default choice is {lit}`(none, none)`. -/
def arrangementSelection (rows arranged : List (List Value)) : CallSelection :=
  if arranged = rows then (none, none) else (some arranged, none)

/-- The selection of a member of {lit}`call` on {lit}`rows`: {lit}`(none, none)` for the value of
the call on the rows, so that the default choice is {lit}`(none, none)`. -/
def memberSelection (context : EvalContext) (call : Aggregate) (rows : List (List Value))
    (member : Value) : CallSelection :=
  if member = call.eval context rows then (none, none) else (none, some member)

/-- The member that a selection stands for: its member, or the value of {lit}`call` on its
arrangement. -/
def memberOf (context : EvalContext) (call : Aggregate) (rows : List (List Value))
    (selection : CallSelection) : Value :=
  selection.2.getD (call.eval context (selection.rowsOr rows))

/-- The step of a call of the first form with selections: {name}`orderFreeStep` of the call. -/
def orderFreeCall (context : EvalContext) (call : Aggregate) :
    Step (List (List Value)) CallSelection Value (Bag (List Value)) Value :=
  (orderFreeStep (call.eval context)).transport (fun _ _ => ()) fun _ _ => (none, none)

/-- The step of a call of the second form with selections: {name}`arrangedStep` of the call. -/
def arrangedCall (context : EvalContext) (call : Aggregate) :
    Step (List (List Value)) CallSelection Value (Bag (List Value)) Value :=
  (arrangedStep (call.eval context)).transport (fun rows s => s.rowsOr rows) arrangementSelection

/-- The step of {lit}`min` or {lit}`max` with selections: {lit}`step` of the extremum class. -/
def memberCall (context : EvalContext) (call : Aggregate)
    (step : Step (List (List Value)) Value Value (Bag (List Value)) Value) :
    Step (List (List Value)) CallSelection Value (Bag (List Value)) Value :=
  step.transport (memberOf context call) (memberSelection context call)

/-- The step of an aggregate call with the choice type {name}`CallSelection`:
{lit}`count(*)` and {lit}`count(x)` in the first form, {lit}`min` and {lit}`max` with the
extremum class ({name}`minStep`, {name}`maxStep`), and each other call in the second form. Its
input is the list of the rows of the group, its form is {name}`Bag.ofList`, and its run is the
value of the call. -/
def callStep (context : EvalContext) :
    Aggregate → Step (List (List Value)) CallSelection Value (Bag (List Value)) Value
  | call@.countRows | call@(.count _) => orderFreeCall context call
  | call@(.min operand collation) => memberCall context call (minStep context operand collation)
  | call@(.max operand collation) => memberCall context call (maxStep context operand collation)
  | call@(.sum _) | call@(.avg _) | call@(.total _) | call@(.jsonGroupArray ..)
  | call@(.jsonGroupObject ..) | call@(.groupConcat ..) => arrangedCall context call

/-- For each context and call: the step of the call has the form {name}`Bag.ofList`. So the steps
of the calls of a group meet the premise of {name}`Certificates.Step.lawful_all`. Proof sketch:
for each constructor, the step is a transport of a step whose form is {name}`Bag.ofList`, so the
equation holds by reduction. -/
theorem callStep_form (context : EvalContext) (call : Aggregate) :
    (callStep context call).form = Bag.ofList := by
  cases call <;> rfl

/-- For each context and call: the step of the call is lawful. Proof sketch: the step of each form
is lawful, and each transport is lawful by {name}`Certificates.Step.lawful_transport`, because the
selection of each valid choice stands for that choice. -/
theorem callStep_lawful (context : EvalContext) (call : Aggregate) :
    (callStep context call).Lawful := by
  have ordered : ∀ c, (arrangedCall context c).Lawful := fun c =>
    Step.lawful_transport (arrangedStep_lawful _) fun rows arranged _ => by
      unfold arrangementSelection CallSelection.rowsOr
      split <;> simp_all
  have member : ∀ c (s : Step (List (List Value)) Value Value (Bag (List Value)) Value),
      s.Lawful → (memberCall context c s).Lawful := fun c s h =>
    Step.lawful_transport h fun rows value _ => by
      unfold memberSelection memberOf
      split <;> simp_all [CallSelection.rowsOr]
  have free : ∀ c : Aggregate,
      (∀ l m : List (List Value), l.Perm m → c.eval context l = c.eval context m) →
      (orderFreeCall context c).Lawful := fun c h =>
    Step.lawful_transport (orderFreeStep_lawful _ h) fun _ _ _ => rfl
  cases call
  case countRows => exact free _ fun _ _ => Aggregate.countRows_perm _
  case count => exact free _ fun _ _ => Aggregate.count_perm _ _
  case min => exact member _ _ (minStep_lawful ..)
  case max => exact member _ _ (maxStep_lawful ..)
  all_goals exact ordered _

/-- For each context, call and list of rows: the default choice of the step of the call is
{lit}`(none, none)`. Proof sketch: the selection of the default arrangement, the rows themselves,
is {lit}`(none, none)` by {name}`arrangementSelection`; the default member of {lit}`min` and
{lit}`max` is the value of the call ({name}`minStep_sample`, {name}`maxStep_sample`), so
{name}`memberSelection` gives {lit}`(none, none)`; the first form gives it for each choice. -/
theorem callStep_default (context : EvalContext) (call : Aggregate) (rows : List (List Value)) :
    (callStep context call).default rows = (none, none) := by
  cases call
  case min => exact ite_eq_left_of_eq_true _ _ (eq_true (minStep_sample ..))
  case max => exact ite_eq_left_of_eq_true _ _ (eq_true (maxStep_sample ..))
  all_goals first | rfl | exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

/-- The run of a call with a selection, as the present list function gives it: the value of the
call on the arrangement of the selection ({name}`CallSelection.rowsOr`), and for {lit}`min` and
{lit}`max` the member of the selection when it has one. -/
def callRun (context : EvalContext) (call : Aggregate) (rows : List (List Value))
    (selection : CallSelection) : Value :=
  match call with
  | .min .. | .max .. => memberOf context call rows selection
  | .countRows | .count _ | .sum _ | .avg _ | .total _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. => call.eval context (selection.rowsOr rows)

/-- For each context, call, list of rows and selection whose arrangement, if it has one, is a
permutation of the rows: the run of the step of the call with the selection is {name}`callRun`:
- for {lit}`min` and {lit}`max`: the member of the selection when it has one, also when the member
  is not valid; else the value of the call on the chosen arrangement;
- for each other call: the value of the call on the chosen arrangement.

The theorem assumes only that a supplied arrangement is a permutation; it does not assume that
the selection is valid. Proof sketch: by the form. The first form does not read the arrangement,
and its value is the same on each permutation. For {lit}`min` and {lit}`max`, both sides reduce
to {name}`memberOf`. For each other call, both sides reduce to the value of the call on the
chosen arrangement. -/
theorem callStep_stepWith (context : EvalContext) (call : Aggregate) (rows : List (List Value))
    (selection : CallSelection) (arranged : selection.1.all (·.isPerm rows) = true) :
    (callStep context call).stepWith rows selection = callRun context call rows selection := by
  have same : ∀ c : Aggregate,
      (∀ l m : List (List Value), l.Perm m → c.eval context l = c.eval context m) →
      c.eval context rows = c.eval context (selection.rowsOr rows) := fun c h => by
    unfold CallSelection.rowsOr
    cases e : selection.1 with
    | none => rfl
    | some l => exact h _ _ (List.isPerm_iff.mp (by simpa [e] using arranged)).symm
  cases call
  case countRows => exact same _ fun _ _ => Aggregate.countRows_perm _
  case count => exact same _ fun _ _ => Aggregate.count_perm _ _
  all_goals rfl

/-- For each context, call and list of rows: the sample of the step of the call is the value that
{name}`Aggregate.eval` gives on the rows. Proof sketch: the default choice is {lit}`(none, none)`
({name}`callStep_default`), and {name}`callStep_stepWith` with it. -/
theorem callStep_sample (context : EvalContext) (call : Aggregate) (rows : List (List Value)) :
    (callStep context call).sample rows = call.eval context rows := by
  unfold Step.sample
  rw [callStep_default, callStep_stepWith _ _ _ _ rfl]
  cases call <;> rfl

end Belay.Sqlite.Model.Resolved
