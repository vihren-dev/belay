import Belay.Sqlite.Model.Certificates.Step
import Belay.Sqlite.Model.Bags.Traverse

set_option doc.verso true

/-!
# One choice for each member of a bag

{lit}`Step.each s` applies the step {lit}`s` to each member of a bag, with an independent choice for
each member: for example a kept row for each class of DISTINCT, or an arrangement for each group.
The meaning is {name}`Belay.Sqlite.Model.Bags.Bag.traverse`; the evaluator applies {lit}`s` to each
member of a list, with the choices of a list of the same length.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {I C R S T : Type}

/-- Whether the choices {lit}`cs` are valid for the inputs {lit}`ls`, in list order: both lists have
the same length, and each choice is valid on its input. -/
def validEach (s : Step I C R S T) : List I → List C → Bool
  | [], [] => true
  | l :: ls, c :: cs => s.valid l c && validEach s ls cs
  | _, _ => false

/-- The step {lit}`s` for each member of a bag, with an independent choice for each member. The
input of the evaluator is a list of inputs of {lit}`s`, and its choice is a list of choices of
{lit}`s`, one for each input in the same order. -/
def each (s : Step I C R S T) : Step (List I) (List C) (List R) (Bag S) (Bag T) where
  form ls := Bag.ofList (ls.map s.form)
  shown rs := Bag.ofList (rs.map s.shown)
  meaning b := b.traverse s.meaning
  valid := s.validEach
  default ls := ls.map s.default
  stepWith ls cs := List.zipWith s.stepWith ls cs

/-- For each lawful step {lit}`s`, list of inputs {lit}`ls` and list of results {lit}`outs`: the
meaning of {lit}`s` over the forms of {lit}`ls` in list order ({name}`List.mapM`) permits
{lit}`outs` if and only if choices {lit}`cs`, valid for {lit}`ls` in list order, have runs that show
{lit}`outs`.
Proof sketch: induction on {lit}`ls`, with the law of {lit}`s` for the first input. -/
private theorem mapM_iff {s : Step I C R S T} (h : s.Lawful) : ∀ (ls : List I) (outs : List T),
    (ls.map s.form).mapM s.meaning outs ↔
      ∃ cs, s.validEach ls cs = true ∧ outs = (List.zipWith s.stepWith ls cs).map s.shown
  | [], outs => by
    simp only [List.map_nil, List.mapM_nil, ND.pure_apply]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨_ | _, v, rfl⟩
      · rfl
      · cases v
  | l :: ls, outs => by
    simp only [List.map_cons, List.mapM_cons, ND.bind_apply, ND.pure_apply, mapM_iff h ls,
      h.meaning_iff]
    constructor
    · rintro ⟨_, ⟨c, v, rfl⟩, _, ⟨cs, vs, rfl⟩, rfl⟩
      exact ⟨c :: cs, by simp [validEach, v, vs], rfl⟩
    · rintro ⟨_ | ⟨c, cs⟩, v, rfl⟩
      · cases v
      · obtain ⟨v, vs⟩ := Bool.and_eq_true_iff.mp v
        exact ⟨_, ⟨c, v, rfl⟩, _, ⟨cs, vs, rfl⟩, rfl⟩

/-- For each step {lit}`s` whose default choices are valid, and each list of inputs {lit}`ls`: the
default choices of {lit}`ls` are valid for {lit}`ls` in list order.
Proof sketch: induction on {lit}`ls`; the default choice of the first input is valid, and the
induction hypothesis gives the other inputs. -/
private theorem validEach_default {s : Step I C R S T} (h : ∀ l, s.valid l (s.default l) = true) :
    ∀ ls : List I, s.validEach ls (ls.map s.default) = true
  | [] => rfl
  | l :: ls => by simp [validEach, h l, validEach_default h ls]

/-- For each lawful step {lit}`s`: the step {lit}`each s`, one independent choice for each member,
is lawful.
Proof sketch: the meaning of a bag of a list is the meaning over the list in list order
({name}`Bag.traverse_ofList`), and the law over a list follows by induction from the law of
{lit}`s` for each input. -/
theorem lawful_each {s : Step I C R S T} (h : s.Lawful) : s.each.Lawful := by
  refine ⟨fun ls out => ?_, validEach_default h.valid_default⟩
  show (Bag.ofList (ls.map s.form)).traverse s.meaning out ↔ _
  rw [Bag.traverse_ofList]
  constructor
  · rintro ⟨outs, m, rfl⟩
    obtain ⟨cs, v, rfl⟩ := (mapM_iff h ls outs).mp m
    exact ⟨cs, v, rfl⟩
  · rintro ⟨cs, v, rfl⟩
    exact ⟨_, (mapM_iff h ls _).mpr ⟨cs, v, rfl⟩, rfl⟩

end Step

end Belay.Sqlite.Model.Certificates
