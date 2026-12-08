import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Certificates.Each
import Belay.Sqlite.Model.Certificates.Pair

set_option doc.verso true

/-!
# Certainty tests of independent parts

A step that does not choose is certain on each input. When each part of
{name}`Belay.Sqlite.Model.Certificates.Step.each`,
{name}`Belay.Sqlite.Model.Certificates.Step.pair` or
{name}`Belay.Sqlite.Model.Certificates.Step.all` has a certainty test, the composed step has one:
it is true when the test of each part is true on its input. These tests need no law of the parts:
the choices of the parts are independent, so equal results of each part give equal results of the
whole. With the law of the composed step,
{name}`Belay.Sqlite.Model.Certificates.CertaintyTest.meaning_eq_sample` then gives its
one result.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace CertaintyTest
variable {I C C₁ C₂ R R₁ R₂ S T T₁ T₂ : Type}

/-- The certainty test of a step that does not choose ({name}`Step.det`): true on each input,
because its one choice is {lean}`()`. -/
def det (form : I → S) (shown : R → T) (meaning : S → ND T) (run : I → R) :
    CertaintyTest (Step.det form shown meaning run) where
  test _ := true
  same_result _ _ _ _ _ _ := rfl

/-- For each certainty test {lit}`t` of a step {lit}`s`, list of inputs {lit}`ls` on each of which
{lit}`t` is true, and all lists of choices {lit}`cs₁` and {lit}`cs₂` that are valid for {lit}`ls`
in list order: the runs with {lit}`cs₁` and {lit}`cs₂` show the same list of results.
Proof sketch: induction on {lit}`ls`; the law of {lit}`t` gives the first result. -/
private theorem each_same {s : Step I C R S T} (t : CertaintyTest s) : ∀ (ls : List I)
    (cs₁ cs₂ : List C), ls.all t.test = true → s.validEach ls cs₁ = true →
      s.validEach ls cs₂ = true →
      (List.zipWith s.stepWith ls cs₁).map s.shown = (List.zipWith s.stepWith ls cs₂).map s.shown
  | [], [], [], _, _, _ => rfl
  | l :: ls, c₁ :: cs₁, c₂ :: cs₂, ht, v₁, v₂ => by
    simp only [List.all_cons, Bool.and_eq_true, Step.validEach] at ht v₁ v₂
    simp only [List.zipWith_cons_cons, List.map_cons,
      t.same_result l ht.1 c₁ c₂ v₁.1 v₂.1, each_same t ls cs₁ cs₂ ht.2 v₁.2 v₂.2]
  | [], _ :: _, _, _, v, _ | [], _, _ :: _, _, _, v | _ :: _, [], _, _, v, _
  | _ :: _, _, [], _, _, v => by simp [Step.validEach] at v

/-- The certainty test of {name}`Step.each`: true on a list of inputs when the test {lit}`t` is true
on each member. -/
def each {s : Step I C R S T} (t : CertaintyTest s) : CertaintyTest s.each where
  test ls := ls.all t.test
  same_result ls ht cs₁ cs₂ v₁ v₂ := by
    show Bag.ofList ((List.zipWith s.stepWith ls cs₁).map s.shown) =
      Bag.ofList ((List.zipWith s.stepWith ls cs₂).map s.shown)
    rw [each_same t ls cs₁ cs₂ ht v₁ v₂]

/-- The certainty test of {name}`Step.pair`: true on an input when the tests {lit}`t₁` and
{lit}`t₂` of both steps are true on it. -/
def pair {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step I C₂ R₂ S T₂} (t₁ : CertaintyTest s₁)
    (t₂ : CertaintyTest s₂) : CertaintyTest (s₁.pair s₂) where
  test l := t₁.test l && t₂.test l
  same_result l ht c c' v v' := by
    simp only [Bool.and_eq_true, Step.pair] at ht v v'
    exact Prod.ext (t₁.same_result l ht.1 _ _ v.1 v'.1) (t₂.same_result l ht.2 _ _ v.2 v'.2)

/-- A step with its certainty test. A list of them gives the steps and the tests of
{name}`Step.all`. -/
abbrev Tested (I C R S T : Type) := (s : Step I C R S T) × CertaintyTest s

/-- For each list {lit}`tested` of steps with tests, input {lit}`l` on which each test is true,
and all lists of choices {lit}`cs₁` and {lit}`cs₂` that are valid for the steps on {lit}`l`: the
runs with {lit}`cs₁` and {lit}`cs₂` show the same list of results.
Proof sketch: induction on {lit}`tested`; the law of the first test gives the first result. -/
private theorem all_same (l : I) : ∀ (tested : List (Tested I C R S T))
    (cs₁ cs₂ : List C), tested.all (·.2.test l) = true →
      Step.validAll (tested.map (·.1)) l cs₁ = true →
      Step.validAll (tested.map (·.1)) l cs₂ = true →
      List.zipWith (fun s r => s.shown r) (tested.map (·.1))
          (List.zipWith (fun s c => s.stepWith l c) (tested.map (·.1)) cs₁) =
        List.zipWith (fun s r => s.shown r) (tested.map (·.1))
          (List.zipWith (fun s c => s.stepWith l c) (tested.map (·.1)) cs₂)
  | [], [], [], _, _, _ => rfl
  | ⟨s, t⟩ :: tested, c₁ :: cs₁, c₂ :: cs₂, ht, v₁, v₂ => by
    simp only [List.all_cons, Bool.and_eq_true, List.map_cons, Step.validAll] at ht v₁ v₂
    have rest := all_same l tested cs₁ cs₂ ht.2 v₁.2 v₂.2
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [t.same_result l ht.1 c₁ c₂ v₁.1 v₂.1, rest]
  | [], _ :: _, _, _, v, _ | [], _, _ :: _, _, _, v | _ :: _, [], _, _, v, _
  | _ :: _, _, [], _, _, v => by simp [Step.validAll] at v

/-- The certainty test of {name}`Step.all` over the steps of {lit}`tested`: true on an input when
the test of each step is true on it. With the empty list it is always true. -/
def all (form : I → S) (tested : List (Tested I C R S T)) :
    CertaintyTest (Step.all form (tested.map (·.1))) where
  test l := tested.all (·.2.test l)
  same_result l ht cs₁ cs₂ v₁ v₂ := all_same l tested cs₁ cs₂ ht v₁ v₂

end CertaintyTest

end Belay.Sqlite.Model.Certificates
