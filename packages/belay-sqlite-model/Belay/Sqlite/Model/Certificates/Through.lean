import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Certificates.Pair

set_option doc.verso true

/-!
# A step that reads a part of a larger input, and a map of its output

A block has one input, for example a group with its row and its values, and each step of the
block reads a part of it. {lit}`Step.through` runs a step on a part of a larger input: the
evaluator reads the part through a projection, and the meaning reads its source through a
projection of a larger source. Steps that read different parts of one input then have one form,
so {name}`Belay.Sqlite.Model.Certificates.Step.pair` and
{name}`Belay.Sqlite.Model.Certificates.Step.all` can combine them, with no projection step and no
extra choice in between. {lit}`Step.mapOut` maps the run and the result of a step, for example
from the records of a block to its output rows, with no extra choice.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {I J C R R' S S' T T' : Type}

namespace Step

/-- The step {lit}`s` on a part of a larger input. The evaluator runs {lit}`s` on
{lit}`input j`, the part of the input {lit}`j`. The form of {lit}`j` is {lit}`form j`, and the
meaning reads the part {lit}`source a` of a source {lit}`a`. The choices are the choices of
{lit}`s` on the part. -/
def through (s : Step I C R S T) (input : J → I) (form : J → S') (source : S' → S) :
    Step J C R S' T where
  form := form
  shown := s.shown
  meaning a := s.meaning (source a)
  valid j := s.valid (input j)
  default j := s.default (input j)
  stepWith j := s.stepWith (input j)

/-- For each lawful step {lit}`s` and all functions {lit}`input`, {lit}`form` and {lit}`source`:
the step {lit}`s` through them is lawful if and only if, for each input {lit}`j`, the meaning of
{lit}`s` on the part of the form of {lit}`j` is its meaning on the form of the part of
{lit}`j`. A sufficient condition is that the two sources are equal for each {lit}`j`.
Proof sketch: the valid choices and the runs on {lit}`j` are those of {lit}`s` on
{lit}`input j`, so the law of {lit}`s` says that both sides permit the same results. -/
theorem lawful_through_iff {s : Step I C R S T} (h : s.Lawful) (input : J → I) (form : J → S')
    (source : S' → S) : (s.through input form source).Lawful ↔
      ∀ j, s.meaning (source (form j)) = s.meaning (s.form (input j)) := by
  constructor
  · intro ht j
    exact ND.ext fun out => (ht.meaning_iff j out).trans (h.meaning_iff (input j) out).symm
  · intro e
    refine ⟨fun j out => ?_, fun j => h.valid_default (input j)⟩
    show s.meaning (source (form j)) out ↔ _
    rw [e j]
    exact h.meaning_iff (input j) out

/-- For each lawful step {lit}`s` and all functions {lit}`input`, {lit}`form` and {lit}`source`
such that, for each input {lit}`j`, the part of the form of {lit}`j` is the form of the part of
{lit}`j`: the step {lit}`s` through them is lawful.
Proof sketch: {name}`lawful_through_iff`. -/
theorem lawful_through {s : Step I C R S T} (h : s.Lawful) {input : J → I} {form : J → S'}
    {source : S' → S} (commutes : ∀ j, source (form j) = s.form (input j)) :
    (s.through input form source).Lawful :=
  (lawful_through_iff h input form source).mpr fun j => by rw [commutes]

/-- The step {lit}`s` with its run mapped by {lit}`run` and its results mapped by {lit}`result`.
The new run shows {lit}`shown`. The choices are the choices of {lit}`s`. -/
def mapOut (s : Step I C R S T) (run : R → R') (shown : R' → T') (result : T → T') :
    Step I C R' S T' where
  form := s.form
  shown := shown
  meaning a := result <$> s.meaning a
  valid := s.valid
  default := s.default
  stepWith l c := run (s.stepWith l c)

/-- For each lawful step {lit}`s` and all functions {lit}`run`, {lit}`shown` and {lit}`result`
such that, for each run {lit}`r` of {lit}`s`, the mapped run shows the mapped result of
{lit}`r`: the mapped step is lawful.
Proof sketch: a mapped result of a valid choice is the result of the mapped run, by the law of
{lit}`s` and the condition. -/
theorem lawful_mapOut {s : Step I C R S T} (h : s.Lawful) {run : R → R'} {shown : R' → T'}
    {result : T → T'} (commutes : ∀ r, shown (run r) = result (s.shown r)) :
    (s.mapOut run shown result).Lawful := by
  refine ⟨fun l out => ?_, h.valid_default⟩
  show (∃ t, s.meaning (s.form l) t ∧ out = result t) ↔
    ∃ c, s.valid l c = true ∧ out = shown (run (s.stepWith l c))
  simp only [commutes, h.meaning_iff]
  constructor
  · rintro ⟨_, ⟨c, v, rfl⟩, rfl⟩
    exact ⟨c, v, rfl⟩
  · rintro ⟨c, v, rfl⟩
    exact ⟨_, ⟨c, v, rfl⟩, rfl⟩

end Step

namespace CertaintyTest

/-- The certainty test of {lit}`s` on the part of the input is a certainty test of {lit}`s`
through a projection: the valid choices and the runs are those of {lit}`s` on the part. -/
def through {s : Step I C R S T} (t : CertaintyTest s) (input : J → I) (form : J → S')
    (source : S' → S) : CertaintyTest (s.through input form source) where
  test j := t.test (input j)
  same_result j := t.same_result (input j)

/-- The certainty test of {lit}`s` is a certainty test of {lit}`s` with a map of its output, when
the mapped run shows the mapped result: equal results of two runs give equal mapped results. -/
def mapOut {s : Step I C R S T} (t : CertaintyTest s) {run : R → R'} {shown : R' → T'}
    {result : T → T'} (commutes : ∀ r, shown (run r) = result (s.shown r)) :
    CertaintyTest (s.mapOut run shown result) where
  test := t.test
  same_result l ht c₁ c₂ v₁ v₂ := by
    show shown (run _) = shown (run _)
    rw [commutes, commutes, t.same_result l ht c₁ c₂ v₁ v₂]

end CertaintyTest

end Belay.Sqlite.Model.Certificates
