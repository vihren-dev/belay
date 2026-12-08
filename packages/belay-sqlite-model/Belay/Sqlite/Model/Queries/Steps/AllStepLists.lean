import Belay.Sqlite.Model.Certificates.CertaintyParts
import Belay.Sqlite.Model.Certificates.Each

set_option doc.verso true

/-!
# The steps of a list of items on one input

A group has one reader for each result column and one for each {lit}`ORDER BY` term, and one
aggregate call for each call that its expressions name. {lit}`Step.all form (items.map step)` is
the step of all of them on the rows of the group. The lemmas here give its run, its validity and
its law for the steps of a list of items, and {lit}`CertaintyTest.allMap` gives its certainty
test from a test of the step of each item.
-/

namespace Belay.Sqlite.Model.Certificates

variable {γ I C R S T : Type}

namespace Step

/-- For each function {lit}`form`, list of steps {lit}`steps`, input {lit}`l` and list of choices
{lit}`choices`: the result that the run of all steps shows is the list of the result that each
step shows for its run with the choice at its position, in list order. The list stops at the
end of the shorter of the two lists.
Proof sketch: induction on the steps and the choices; each step shows its part of the run. -/
theorem all_shown_stepWith (form : I → S) :
    ∀ (steps : List (Step I C R S T)) (l : I) (choices : List C),
      (all form steps).shown ((all form steps).stepWith l choices) =
        List.zipWith (fun s c => s.shown (s.stepWith l c)) steps choices
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | s :: steps, l, c :: choices => by
    have rest := all_shown_stepWith form steps l choices
    simp only [all, List.zipWith_cons_cons] at rest ⊢
    rw [rest]

/-- For each list of steps {lit}`steps`, input {lit}`l` and list of choices {lit}`choices`: the
choices are valid for the steps on {lit}`l` if and only if
- the two lists have the same length, and
- each choice is valid on {lit}`l` for the step at its position.
Proof sketch: induction on the steps and the choices. -/
theorem validAll_iff : ∀ (steps : List (Step I C R S T)) (l : I) (choices : List C),
    validAll steps l choices = true ↔
      steps.length = choices.length ∧ ∀ p ∈ steps.zip choices, p.1.valid l p.2 = true
  | [], _, [] => by simp [validAll]
  | [], _, _ :: _ | _ :: _, _, [] => by simp [validAll]
  | s :: steps, l, c :: choices => by
    simp [validAll, validAll_iff steps l choices, and_left_comm]

/-- For each list of items {lit}`items`, step {lit}`step` of each item, choice {lit}`choice` of
each item and input {lit}`l`: the choices of the items are valid for the steps of the items on
{lit}`l` exactly when the choice of each item is valid for its step.
Proof sketch: induction on the items. -/
theorem validAll_map (step : γ → Step I C R S T) (choice : γ → C) (l : I) :
    ∀ items : List γ, validAll (items.map step) l (items.map choice) =
      items.all fun item => (step item).valid l (choice item)
  | [] => rfl
  | item :: items => by simp [validAll, validAll_map step choice l items]

/-- For each list of items {lit}`items`, step {lit}`step` of each item, input {lit}`l` and list
of choices {lit}`choices`: the choices are valid for the steps of the items on {lit}`l` if and
only if
- the two lists have the same length, and
- each choice is valid on {lit}`l` for the step of the item at its position.
Proof sketch: {name}`Step.validAll_iff`, with the pairs of the steps as the images of the pairs
of the items. -/
theorem validAll_map_iff (step : γ → Step I C R S T) (items : List γ) (l : I)
    (choices : List C) : validAll (items.map step) l choices = true ↔
      items.length = choices.length ∧ ∀ p ∈ items.zip choices, (step p.1).valid l p.2 = true := by
  rw [validAll_iff, List.length_map, List.zip_map_left]
  refine and_congr_right fun _ => ⟨fun all p m => ?_, fun all p m => ?_⟩
  · exact all (step p.1, p.2) (List.mem_map.mpr ⟨p, m, rfl⟩)
  · obtain ⟨q, inZip, rfl⟩ := List.mem_map.mp m
    exact all q inZip

/-- For each step {lit}`s`, list of inputs {lit}`inputs` and choice {lit}`choice` of each input:
the choices of the inputs are valid for the inputs in list order ({name}`Step.validEach`) exactly
when the choice of each input is valid on it.
Proof sketch: induction on the inputs. -/
theorem validEach_map (s : Step I C R S T) (choice : I → C) :
    ∀ inputs : List I, s.validEach inputs (inputs.map choice) =
      inputs.all fun input => s.valid input (choice input)
  | [] => rfl
  | input :: inputs => by simp [validEach, validEach_map s choice inputs]

/-- For each function {lit}`form`, step {lit}`step` of each item and list {lit}`items` such that
the step of each item of the list is lawful and has the form {lit}`form`: the steps of the items
on one input are lawful.
Proof sketch: {name}`lawful_all`, with the steps of the list as the images of the items. -/
theorem lawful_allMap (form : I → S) (step : γ → Step I C R S T) (items : List γ)
    (lawful : ∀ item ∈ items, (step item).Lawful)
    (forms : ∀ item ∈ items, ∀ l, (step item).form l = form l) :
    (all form (items.map step)).Lawful :=
  lawful_all form _ fun s member => by
    obtain ⟨item, itemMember, rfl⟩ := List.mem_map.mp member
    exact ⟨lawful item itemMember, forms item itemMember⟩

end Step

namespace CertaintyTest

/-- For each step {lit}`step` and certainty test {lit}`test` of each item, list {lit}`items`,
input {lit}`l` on which the test of each item is true, and all lists of choices that are valid
for the steps of the items on {lit}`l`: the runs with the two lists show the same list.
Proof sketch: induction on {lit}`items`; the law of the first test gives the first result. -/
private theorem allMap_same (step : γ → Step I C R S T) (test : ∀ item, CertaintyTest (step item))
    (l : I) : ∀ (items : List γ) (choices₁ choices₂ : List C),
      items.all (fun item => (test item).test l) = true →
      Step.validAll (items.map step) l choices₁ = true →
      Step.validAll (items.map step) l choices₂ = true →
      List.zipWith (fun s c => s.shown (s.stepWith l c)) (items.map step) choices₁ =
        List.zipWith (fun s c => s.shown (s.stepWith l c)) (items.map step) choices₂
  | [], _, _, _, _, _ => by simp
  | item :: items, c₁ :: choices₁, c₂ :: choices₂, ht, v₁, v₂ => by
    simp only [List.all_cons, Bool.and_eq_true, List.map_cons, Step.validAll] at ht v₁ v₂
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [(test item).same_result l ht.1 c₁ c₂ v₁.1 v₂.1,
      allMap_same step test l items choices₁ choices₂ ht.2 v₁.2 v₂.2]
  | _ :: _, [], _, _, v, _ | _ :: _, _, [], _, _, v => by simp [Step.validAll] at v

/-- The certainty test of the steps of the items of a list on one input
({name}`Step.all`): true on an input when the test of the step of each item is true on it. With
no items it is always true. -/
def allMap (form : I → S) (step : γ → Step I C R S T) (test : ∀ item, CertaintyTest (step item))
    (items : List γ) : CertaintyTest (Step.all form (items.map step)) where
  test l := items.all fun item => (test item).test l
  same_result l ht c₁ c₂ v₁ v₂ := by
    rw [Step.all_shown_stepWith, Step.all_shown_stepWith]
    exact allMap_same step test l items c₁ c₂ ht v₁ v₂

end CertaintyTest

end Belay.Sqlite.Model.Certificates
