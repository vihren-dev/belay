import Belay.Sqlite.Model.Certificates.Chain

set_option doc.verso true

/-!
# A choice made once and read by a block of steps

A step {lit}`s₀` chooses once, for example the arrangement of a partition of a window. Each step
of a block then reads the chosen value and the original input, for example the window function of
each row. The block is a family of steps, one for each run of {lit}`s₀`. In the meaning, the block
reads the result of {lit}`s₀` and the original source.

{lit}`Step.once` is a chain ({name}`Belay.Sqlite.Model.Certificates.Step.chain`): the first step
runs {lit}`s₀` and keeps its input ({lit}`Step.keepInput`), and the second step runs the block of
the chosen value ({lit}`Step.readBlock`). -/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {I C C₀ R R₀ S T T₀ : Type}

/-- The step {lit}`s₀` that also keeps its input: its run is the pair of the input and the run of
{lit}`s₀`, and its result is the pair of the source and the result of {lit}`s₀`. -/
def keepInput (s₀ : Step I C₀ R₀ S T₀) : Step I C₀ (I × R₀) S (S × T₀) where
  form := s₀.form
  shown r := (s₀.form r.1, s₀.shown r.2)
  meaning a := (fun t => (a, t)) <$> s₀.meaning a
  valid := s₀.valid
  default := s₀.default
  stepWith l c := (l, s₀.stepWith l c)

/-- For each lawful step {lit}`s₀`: the step {lit}`s₀` that keeps its input is lawful.
Proof sketch: the source part of each result is the form of the input, and the law of {lit}`s₀`
gives the other part. -/
theorem lawful_keepInput {s₀ : Step I C₀ R₀ S T₀} (h : s₀.Lawful) : s₀.keepInput.Lawful := by
  refine ⟨fun l out => ?_, h.valid_default⟩
  show (∃ t, s₀.meaning (s₀.form l) t ∧ out = (s₀.form l, t)) ↔
    ∃ c, s₀.valid l c = true ∧ out = (s₀.form l, s₀.shown (s₀.stepWith l c))
  constructor
  · rintro ⟨t, m, rfl⟩
    obtain ⟨c, v, rfl⟩ := h.complete m
    exact ⟨c, v, rfl⟩
  · rintro ⟨c, v, rfl⟩
    exact ⟨_, h.sound v, rfl⟩

/-- The block of steps that reads a chosen value. Its input is the pair of an input {lit}`l` and a
run {lit}`r₀` of {lit}`s₀`, and it runs the step {lit}`block r₀` on {lit}`l`. Its meaning reads the
pair of a source and a result {lit}`t₀` of {lit}`s₀` through {lit}`meaningAt t₀`. The result of a
run is {lit}`shown`, the same for each step of the family. -/
def readBlock (s₀ : Step I C₀ R₀ S T₀) (shown : R → T) (meaningAt : T₀ → S → ND T)
    (block : R₀ → Step I C R S T) : Step (I × R₀) C R (S × T₀) T where
  form p := (s₀.form p.1, s₀.shown p.2)
  shown := shown
  meaning a := meaningAt a.2 a.1
  valid p c := (block p.2).valid p.1 c
  default p := (block p.2).default p.1
  stepWith p c := (block p.2).stepWith p.1 c

/-- The conditions on a block under which {lit}`Step.once` is lawful. For each run {lit}`r₀` of
{lit}`s₀`, each field is one proposition about the step {lit}`block r₀`. -/
structure BlockLawful (s₀ : Step I C₀ R₀ S T₀) (shown : R → T) (meaningAt : T₀ → S → ND T)
    (block : R₀ → Step I C R S T) : Prop where
  /-- For each run {lit}`r₀`: the step {lit}`block r₀` is lawful. -/
  lawful : ∀ r₀, (block r₀).Lawful
  /-- For each run {lit}`r₀` and input {lit}`l`: the form of {lit}`l` for {lit}`block r₀` is the
  form of {lit}`l` for {lit}`s₀`. -/
  form_eq : ∀ r₀ l, (block r₀).form l = s₀.form l
  /-- For each run {lit}`r₀` and run {lit}`r` of the block: {lit}`block r₀` shows {lit}`r` as
  {lit}`shown` does. -/
  shown_eq : ∀ r₀ r, (block r₀).shown r = shown r
  /-- For each run {lit}`r₀` and input {lit}`l`: the meaning of {lit}`block r₀` on the form of
  {lit}`l` is {lit}`meaningAt` of the result that {lit}`r₀` shows, on the same form. The condition
  says nothing about a source that is not the form of an input. -/
  meaning_eq : ∀ r₀ l, (block r₀).meaning (s₀.form l) = meaningAt (s₀.shown r₀) (s₀.form l)

/-- For each block that meets the conditions {name}`BlockLawful`: the block that reads a chosen
value is lawful.
Proof sketch: on the input of a pair of {lit}`l` and {lit}`r₀`, the conditions turn the law of the
step {lit}`block r₀` on {lit}`l` into the law of the block. -/
theorem lawful_readBlock {s₀ : Step I C₀ R₀ S T₀} {shown : R → T} {meaningAt : T₀ → S → ND T}
    {block : R₀ → Step I C R S T} (h : BlockLawful s₀ shown meaningAt block) :
    (readBlock s₀ shown meaningAt block).Lawful := by
  refine ⟨fun ⟨l, r₀⟩ out => ?_, fun ⟨l, r₀⟩ => (h.lawful r₀).valid_default l⟩
  show meaningAt (s₀.shown r₀) (s₀.form l) out ↔
    ∃ c, (block r₀).valid l c = true ∧ out = shown ((block r₀).stepWith l c)
  rw [← h.meaning_eq, ← h.form_eq r₀ l, (h.lawful r₀).meaning_iff]
  simp only [h.shown_eq]

/-- The step {lit}`s₀` chooses once, and the step {lit}`block r₀` reads its run {lit}`r₀` and the
original input. The choice is the pair of the choice of {lit}`s₀` and the choice of the block. The
meaning permits each result of {lit}`meaningAt t₀` for a result {lit}`t₀` of {lit}`s₀`
({lit}`Step.once_meaning`). -/
def once (s₀ : Step I C₀ R₀ S T₀) (shown : R → T) (meaningAt : T₀ → S → ND T)
    (block : R₀ → Step I C R S T) : Step I (C₀ × C) R S T :=
  s₀.keepInput.chain (readBlock s₀ shown meaningAt block)

/-- For each step {lit}`s₀`, function {lit}`shown`, family {lit}`meaningAt`, block and source
{lit}`a`: the meaning of {name}`once` on {lit}`a` permits exactly the results of
{lit}`meaningAt t₀ a` for the results {lit}`t₀` of {lit}`s₀` on {lit}`a`. -/
theorem once_meaning (s₀ : Step I C₀ R₀ S T₀) (shown : R → T) (meaningAt : T₀ → S → ND T)
    (block : R₀ → Step I C R S T) (a : S) :
    (once s₀ shown meaningAt block).meaning a = s₀.meaning a >>= fun t₀ => meaningAt t₀ a :=
  ND.ext fun out => by
    simp only [once, chain, keepInput, readBlock, ND.bind_apply, ND.map_apply]
    constructor
    · rintro ⟨_, ⟨t₀, m, rfl⟩, r⟩
      exact ⟨t₀, m, r⟩
    · rintro ⟨t₀, m, r⟩
      exact ⟨(a, t₀), ⟨t₀, m, rfl⟩, r⟩

/-- For each lawful step {lit}`s₀` and each block that meets the conditions {name}`BlockLawful`:
the step {name}`once`, a choice made once and read by the block, is lawful.
Proof sketch: {name}`once` is a chain; {name}`lawful_keepInput` and {name}`lawful_readBlock` give
the law of its two steps, and the form of the block is the result that the first step shows. -/
theorem lawful_once {s₀ : Step I C₀ R₀ S T₀} {shown : R → T} {meaningAt : T₀ → S → ND T}
    {block : R₀ → Step I C R S T} (h₀ : s₀.Lawful) (h : BlockLawful s₀ shown meaningAt block) :
    (once s₀ shown meaningAt block).Lawful :=
  lawful_chain (lawful_keepInput h₀) (lawful_readBlock h) fun _ => rfl

end Step

end Belay.Sqlite.Model.Certificates
