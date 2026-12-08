import Belay.Sqlite.Model.Certificates.Step

set_option doc.verso true

/-!
# Independent steps on one input

{lit}`Step.pair` runs two steps on the same input, each with its own choice, for example two
aggregates of one group. {lit}`Step.all` folds this over a list of steps of one type, for example
the aggregates of a select list. The choices are independent: the meaning permits each
combination of the results of the steps. For steps on different parts of an input, each
part of the pair is a chain of its own projection step
({name}`Belay.Sqlite.Model.Certificates.Step.det`) from the common input and its step.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {I C C₁ C₂ R R₁ R₂ S T T₁ T₂ : Type}

/-- The steps {lit}`s₁` and {lit}`s₂` on the same input, with independent choices. The meaning
permits each pair of a result of {lit}`s₁` and a result of {lit}`s₂`. The form is the form of
{lit}`s₁`; the law needs the same form for {lit}`s₂` ({lit}`lawful_pair`). -/
def pair (s₁ : Step I C₁ R₁ S T₁) (s₂ : Step I C₂ R₂ S T₂) :
    Step I (C₁ × C₂) (R₁ × R₂) S (T₁ × T₂) where
  form := s₁.form
  shown r := (s₁.shown r.1, s₂.shown r.2)
  meaning a out := s₁.meaning a out.1 ∧ s₂.meaning a out.2
  valid l c := s₁.valid l c.1 && s₂.valid l c.2
  default l := (s₁.default l, s₂.default l)
  stepWith l c := (s₁.stepWith l c.1, s₂.stepWith l c.2)

/-- For all steps {lit}`s₁` and {lit}`s₂` such that
- {lit}`s₁` is lawful,
- {lit}`s₂` is lawful, and
- for each input {lit}`l`, the forms of {lit}`l` for {lit}`s₁` and for {lit}`s₂` are equal:

the pair of {lit}`s₁` and {lit}`s₂` is lawful.
Proof sketch: the law of each step gives the choice for its part of the result, and the pair of
the two choices is valid exactly when each part is valid. -/
theorem lawful_pair {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step I C₂ R₂ S T₂} (h₁ : s₁.Lawful)
    (h₂ : s₂.Lawful) (forms : ∀ l, s₂.form l = s₁.form l) : (s₁.pair s₂).Lawful := by
  refine ⟨fun l out => ⟨?_, ?_⟩, fun l => ?_⟩
  · rintro ⟨m₁, m₂⟩
    change s₂.meaning (s₁.form l) out.2 at m₂
    rw [← forms] at m₂
    obtain ⟨c₁, v₁, e₁⟩ := h₁.complete m₁
    obtain ⟨c₂, v₂, e₂⟩ := h₂.complete m₂
    exact ⟨(c₁, c₂), by simp [pair, v₁, v₂], Prod.ext e₁ e₂⟩
  · rintro ⟨⟨c₁, c₂⟩, v, rfl⟩
    obtain ⟨v₁, v₂⟩ := Bool.and_eq_true_iff.mp v
    refine ⟨h₁.sound v₁, ?_⟩
    show s₂.meaning (s₁.form l) _
    rw [← forms]
    exact h₂.sound v₂
  · simp [pair, h₁.valid_default, h₂.valid_default]

/-- Whether the choices {lit}`cs` are valid for the steps {lit}`steps` on the input {lit}`l`: both
lists have the same length, and each choice is valid on {lit}`l` for its step. -/
def validAll : List (Step I C R S T) → I → List C → Bool
  | [], _, [] => true
  | s :: ss, l, c :: cs => s.valid l c && validAll ss l cs
  | _, _, _ => false

/-- The steps of the list {lit}`steps` on the same input, with an independent choice for each step.
The meaning permits each list with one result of each step, in list order. The form is
{lit}`form`; the law needs the same form for each step ({lit}`lawful_all`). With an empty list, the
step permits only the empty list. -/
def all (form : I → S) (steps : List (Step I C R S T)) : Step I (List C) (List R) S (List T) where
  form := form
  shown rs := List.zipWith (fun s r => s.shown r) steps rs
  meaning a := steps.mapM fun s => s.meaning a
  valid := validAll steps
  default l := steps.map fun s => s.default l
  stepWith l cs := List.zipWith (fun s c => s.stepWith l c) steps cs

/-- For each function {lit}`form` and list of steps {lit}`steps` such that each step of the list is
lawful and has the form {lit}`form`: the steps of the list on the same input are lawful.
Proof sketch: induction on the list. For the first step, its law gives the choice of the first
result, and the induction hypothesis gives the choices of the other results. -/
theorem lawful_all (form : I → S) :
    ∀ steps : List (Step I C R S T), (∀ s ∈ steps, s.Lawful ∧ ∀ l, s.form l = form l) →
      (all form steps).Lawful
  | [], _ => by
    refine ⟨fun l out => ?_, fun _ => rfl⟩
    simp only [all, List.mapM_nil, ND.pure_apply, List.zipWith_nil_left]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  | s :: ss, hs => by
    have ih := lawful_all form ss fun t ht => hs t (List.mem_cons_of_mem _ ht)
    obtain ⟨h, hform⟩ := hs s (List.mem_cons_self ..)
    refine ⟨fun l out => ?_, fun l => ?_⟩
    · have hm : ∀ x,
          s.meaning (form l) x ↔ ∃ c, s.valid l c = true ∧ x = s.shown (s.stepWith l c) :=
        fun x => hform l ▸ h.meaning_iff l x
      simp only [all, List.mapM_cons, ND.bind_apply, ND.pure_apply, hm]
      constructor
      · rintro ⟨_, ⟨c, v, rfl⟩, xs, m, rfl⟩
        obtain ⟨cs, vs, rfl⟩ := ih.complete m
        exact ⟨c :: cs, by simp [all, validAll, v] at vs ⊢; exact vs, rfl⟩
      · rintro ⟨_ | ⟨c, cs⟩, v, rfl⟩
        · cases v
        · obtain ⟨v, vs⟩ := Bool.and_eq_true_iff.mp v
          exact ⟨_, ⟨c, v, rfl⟩, _, ih.sound (c := cs) vs, rfl⟩
    · have := ih.valid_default l
      simp only [all] at this
      simp [all, validAll, h.valid_default l, this]

end Step

end Belay.Sqlite.Model.Certificates
