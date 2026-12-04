import Belay.Sqlite.Model.Queries.Steps.AggregateSteps
import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateValid
import Belay.Sqlite.Model.Certificates.SameResults

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# The step of an aggregate call, with the choice of the certificate

{lit}`callStep context call` is the step of one aggregate call over the rows of its group. Its
choice is the choice of the certificate of the evaluator ({name}`CallChoice`), its check of a
choice is {name}`CallChoice.valid`, and its run is {name}`Aggregate.eval` with the choice. So the
step and the evaluator are one definition, and a valid choice of the step is a valid choice of
the certificate. The call relation chooses an extremum value or evaluates an arrangement of the
rows. The proofs below connect this relation to the step for each form of call.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- All values permitted by an aggregate call. For a minimum or maximum, choose a value
from {name}`extremumClass`. For each other call, evaluate one arrangement with
{name}`Bag.aggregate`. For example, count returns the same integer on every arrangement. -/
def callMeaning (context : EvalContext) : Aggregate → Bag (List Value) → ND Value
  | .min operand collation, rows =>
    extremumClass collation.compare (rows.map (operand.eval context))
  | .max operand collation, rows =>
    extremumClass (fun a b => collation.compare b a) (rows.map (operand.eval context))
  | call@.countRows, rows | call@(.count _), rows | call@(.sum _), rows
  | call@(.avg _), rows | call@(.total _), rows | call@(.jsonGroupArray ..), rows
  | call@(.jsonGroupObject ..), rows | call@(.groupConcat ..), rows => rows.aggregate (fun group => call.eval context group)

/-- The step of an aggregate call: its input is the list of the rows of the group, its form is
{name}`Bag.ofList`, its meaning is {name}`callMeaning`, a choice is valid when
{name}`CallChoice.valid` is true, the default choice is {lean}`({} : CallChoice)`, and its run is
{name}`Aggregate.eval` with the choice. -/
def callStep (context : EvalContext) (call : Aggregate) :
    Step (List (List Value)) CallChoice Value (Bag (List Value)) Value where
  form := Bag.ofList
  shown := id
  meaning := callMeaning context call
  valid rows choice := choice.valid context rows call
  default _ := {}
  stepWith rows choice := call.eval context rows choice

/-- For each context, call and list of rows: the sample of the step of the call is the value that
{name}`Aggregate.eval` gives on the rows with the default choice. -/
theorem callStep_sample (context : EvalContext) (call : Aggregate) (rows : List (List Value)) :
    (callStep context call).sample rows = call.eval context rows := rfl

/-- For each context, list of rows, call and choice that is valid for the call on the rows: the
rows that the choice arranges ({name}`CallChoice.arrange`) are a permutation of the rows. Proof
sketch: without an arrangement, the rows are a permutation of themselves; with one, the check of
the arrangement in {name}`CallChoice.valid` gives the permutation. -/
theorem CallChoice.arrange_perm {context : EvalContext} {rows : List (List Value)}
    {call : Aggregate} {choice : CallChoice} (valid : choice.valid context rows call = true) :
    (choice.arrange rows).Perm rows := by
  unfold CallChoice.arrange
  unfold CallChoice.valid at valid
  cases e : choice.rows with
  | none => exact .refl rows
  | some l => exact List.isPerm_iff.mp (by simp_all)

/-- For each context and call such that
- the meaning of the call is the meaning of {name}`arrangedStep` of its value on a list, and
- the value of the call with a choice is its value on the arrangement of the choice:

the step of the call has the results of {name}`arrangedStep` ({name}`Step.SameResults`). Proof
sketch: a valid choice runs on its arrangement, which is a permutation; an arrangement that is a
permutation is the choice with only this arrangement, which is valid. -/
theorem sameResults_arranged (context : EvalContext) (call : Aggregate)
    (meaning : ∀ bag, callMeaning context call bag =
      (arrangedStep fun rows => call.eval context rows).meaning bag)
    (runs : ∀ rows (choice : CallChoice),
      call.eval context rows choice = call.eval context (choice.arrange rows)) :
    Step.SameResults (callStep context call) (arrangedStep fun rows => call.eval context rows) where
  meaning_eq _ := meaning _
  sound rows choice valid :=
    ⟨choice.arrange rows, List.isPerm_iff.mpr (CallChoice.arrange_perm valid), runs rows choice⟩
  covers rows arranged valid := ⟨{ rows := some arranged }, by
    simp only [callStep, CallChoice.valid, Option.all_some, Option.all_none, Bool.and_true]
    exact valid, runs rows _⟩
  valid_default _ := rfl

/-- For each context and call such that
- the meaning of the call is the meaning of {name}`orderFreeStep` of its value on a list,
- the value of the call with a choice is its value on the arrangement of the choice, and
- the value of the call is the same on two lists that are permutations of each other:

the step of the call has the results of {name}`orderFreeStep` ({name}`Step.SameResults`). Proof
sketch: each valid choice arranges a permutation of the rows, which gives the value on the rows;
the default choice gives the one result of {name}`orderFreeStep`. -/
theorem sameResults_orderFree (context : EvalContext) (call : Aggregate)
    (meaning : ∀ bag, callMeaning context call bag =
      (orderFreeStep fun rows => call.eval context rows).meaning bag)
    (runs : ∀ rows (choice : CallChoice),
      call.eval context rows choice = call.eval context (choice.arrange rows))
    (perm : ∀ l m : List (List Value), l.Perm m → call.eval context l = call.eval context m) :
    Step.SameResults (callStep context call)
      (orderFreeStep fun rows => call.eval context rows) where
  meaning_eq _ := meaning _
  sound rows choice valid := ⟨(), rfl, (runs rows choice).trans
    (perm _ _ (CallChoice.arrange_perm valid))⟩
  covers _ _ _ := ⟨{}, rfl, rfl⟩
  valid_default _ := rfl

end Belay.Sqlite.Model.Resolved
