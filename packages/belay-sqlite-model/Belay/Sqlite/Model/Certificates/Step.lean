import Belay.Sqlite.Model.Bags.ND

set_option doc.verso true

/-!
# A step that chooses

A step of a query has two forms. Its meaning is a set of results over bags: the results that
SQLite may give. Its evaluator computes on lists and takes a *choice*: for example an
arrangement of the rows of a group. One law connects the two forms ({lit}`Step.Lawful`): the
meaning permits exactly the results that the evaluator shows for the valid choices. A
certificate is the choices of the steps of a query, and the default choices give the sample.
The combinators of this directory compose steps with the law into steps with the law.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

/-- A step of a query, as a meaning and as an evaluator that takes a choice. The type
parameters:
- {lit}`Input`: the input of the evaluator, for example a list of rows;
- {lit}`Choice`: the choice of the step, for example an arrangement;
- {lit}`Run`: the output of the evaluator, for example a list of rows or a value;
- {lit}`Source`: the input of the meaning, for example a bag of rows;
- {lit}`Result`: the results of the meaning, for example a bag of rows or a value.

A step that does not choose has the choice type {lean}`Unit` ({lit}`Step.det`). The run type can
hold more than the result, for example a fault of the run; {lit}`shown` then drops it. -/
structure Step (Input Choice Run Source Result : Type) where
  /-- The input of the meaning for an input of the evaluator: the bag of a list of rows, or the
  tie groups, each as a bag, of a list of lists. -/
  form : Input → Source
  /-- The result of the meaning that a run shows: the bag of a list of rows, or the identity for
  a value. -/
  shown : Run → Result
  /-- The meaning: the results that SQLite may give for an input. -/
  meaning : Source → ND Result
  /-- Whether the step permits a choice on an input of the evaluator. A choice can be valid on
  one input and not on another, for example an arrangement of one group. -/
  valid : Input → Choice → Bool
  /-- The default choice of an input: the choice of the sample, for example the list as it is. -/
  default : Input → Choice
  /-- The evaluator of the step with a choice. -/
  stepWith : Input → Choice → Run

namespace Step
variable {I C R S T : Type}

/-- The run of the sample: the evaluator with the default choice. -/
def sample (s : Step I C R S T) (l : I) : R := s.stepWith l (s.default l)

/-- The law of a step. Each field is one proposition. -/
structure Lawful (s : Step I C R S T) : Prop where
  /-- For each input {lit}`l` of the evaluator and each result {lit}`out`: the meaning of the form
  of {lit}`l` permits {lit}`out` if and only if a choice {lit}`c` exists that is valid on {lit}`l`
  and whose run on {lit}`l` shows {lit}`out`. The law says nothing about an input of the meaning
  that is not the form of an input of the evaluator. -/
  meaning_iff : ∀ l out, s.meaning (s.form l) out ↔
    ∃ c, s.valid l c = true ∧ out = s.shown (s.stepWith l c)
  /-- For each input {lit}`l` of the evaluator: the default choice of {lit}`l` is valid on {lit}`l`.
  -/
  valid_default : ∀ l, s.valid l (s.default l) = true

/-- For each lawful step {lit}`s`, input {lit}`l` and choice {lit}`c` that is valid on {lit}`l`: the
meaning of the form of {lit}`l` permits the result that the run with {lit}`c` shows (soundness).
Proof sketch: the law {name}`Lawful.meaning_iff`, from right to left, with the choice {lit}`c`. -/
theorem Lawful.sound {s : Step I C R S T} (h : s.Lawful) {l : I} {c : C}
    (valid : s.valid l c = true) : s.meaning (s.form l) (s.shown (s.stepWith l c)) :=
  (h.meaning_iff l _).mpr ⟨c, valid, rfl⟩

/-- For each lawful step {lit}`s`, input {lit}`l` and result {lit}`out` that the meaning of the form
of {lit}`l` permits: a choice {lit}`c` that is valid on {lit}`l` has a run that shows {lit}`out`
(completeness).
Proof sketch: the law {name}`Lawful.meaning_iff`, from left to right. -/
theorem Lawful.complete {s : Step I C R S T} (h : s.Lawful) {l : I} {out : T}
    (permitted : s.meaning (s.form l) out) :
    ∃ c, s.valid l c = true ∧ out = s.shown (s.stepWith l c) :=
  (h.meaning_iff l out).mp permitted

/-- For each lawful step {lit}`s` and input {lit}`l`: the meaning of the form of {lit}`l` permits
the result that the sample of {lit}`l` shows. The sample is a permitted result, not a claim that
SQLite gives it.
Proof sketch: soundness ({name}`Lawful.sound`) with the default choice, which is valid. -/
theorem Lawful.sample {s : Step I C R S T} (h : s.Lawful) (l : I) :
    s.meaning (s.form l) (s.shown (s.sample l)) :=
  h.sound (h.valid_default l)

/-- A step that does not choose: its evaluator is the function {lit}`run`, its meaning is
{lit}`meaning`, and its one choice is {lean}`()`. Filters, maps and ORDER BY with a total order
are such steps. -/
def det (form : I → S) (shown : R → T) (meaning : S → ND T) (run : I → R) : Step I Unit R S T where
  form := form
  shown := shown
  meaning := meaning
  valid _ _ := true
  default _ := ()
  stepWith l _ := run l

/-- For all functions {lit}`form`, {lit}`shown`, {lit}`meaning` and {lit}`run`: the step {name}`det`
of them is lawful if and only if, for each input {lit}`l`, the meaning of the form of {lit}`l`
permits only the result that the run of {lit}`l` shows. So the law of a step that does not choose
says that its list function gives a list of the result of its bag function.
Proof sketch: the only choice is {lean}`()`, and it is valid; a set with one result is
{lit}`pure` of it ({name}`ND.ext`). -/
theorem lawful_det (form : I → S) (shown : R → T) (meaning : S → ND T) (run : I → R) :
    (det form shown meaning run).Lawful ↔ ∀ l, meaning (form l) = pure (shown (run l)) := by
  constructor
  · intro h l
    refine ND.ext fun out => ⟨fun m => ?_, fun e => ?_⟩
    · obtain ⟨_, _, rfl⟩ := h.complete m
      rfl
    · rw [ND.pure_apply] at e
      subst e
      exact h.sound (c := ()) rfl
  · intro h
    refine ⟨fun l out => ?_, fun _ => rfl⟩
    show meaning (form l) out ↔ ∃ _ : Unit, true = true ∧ out = shown (run l)
    rw [h l, ND.pure_apply]
    exact ⟨fun e => ⟨(), rfl, e⟩, fun ⟨_, _, e⟩ => e⟩

end Step

end Belay.Sqlite.Model.Certificates
