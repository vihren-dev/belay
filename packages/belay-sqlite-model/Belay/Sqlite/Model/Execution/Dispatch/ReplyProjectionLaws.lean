module

public import Belay.Sqlite.Model.Execution.Dispatch.ReplyProjection
public import Belay.Sqlite.Model.Execution.Dispatch.RowDeliveryLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReplyProjection
import all Belay.Sqlite.Model.Execution.Claims.OutputModel

public section

set_option doc.verso true

/-! Relate the executable samples to the actual statement predicate.
Predicate-only alternatives may be missing, even when a sample matches. -/

namespace Belay.Sqlite.Model.ReplyProjection

open Belay.Core.Symbolic

variable {α β S : Type}

/-- Interpret a descriptor with a fixed successor under the given row
predicate. Project the same complete sequence that the predicate allowed. -/
def meaning (p : ReplyProjection α β) (stop : Option Nat) (s : S)
    (permits : Bags.Ranked ResultRow → Prop) (out : Output) : ND (β × S) :=
  match out with
  | .done n => pure (p.done n, s)
  | .error code => pure (p.error code, s)
  | .unmodeled _ => fun _ => False
  | .rows _ | .oneOf _ | .permitted _ =>
    (fun xs => (p.rows (RowDelivery.observe p.project stop xs), s)) <$>
      (Output.Permits permits out : ND (List ResultRow))

/-- Keep only the explicit sample on a predicate result. The sample
itself still denotes every order of its ranked rows. -/
def sampled : Output → Output
  | .permitted r => .rows r
  | .rows r => .rows r
  | .oneOf rs => .oneOf rs
  | .done n => .done n
  | .error code => .error code
  | .unmodeled reason => .unmodeled reason


/-- For every projection, stop, requested reply, fixed successor,
predicate and output, {name}`examples` satisfies {name}`Representatives`
for {name}`meaning` on {name}`sampled`. Unmodeled outputs have no
witnesses. Other predicate alternatives are outside this conclusion.
Proof sketch: recover the projected delivery from its encoding and
use the representation theorems for a single ranking or a list. -/
theorem examples_correct [DecidableEq α] (p : ReplyProjection α β) (stop : Option Nat) (wanted : β)
    (s : S) (permits : Bags.Ranked ResultRow → Prop) (out : Output) :
    Representatives wanted (fun z => z ∈ p.examples stop wanted s out)
      (p.meaning stop s permits (sampled out)) := by
  have inj : Function.Injective p.rows := fun a b eq =>
    (p.recover a).symm.trans ((congrArg p.decode eq).trans (p.recover b))
  have reflect : ∀ a, p.rows a = wanted → a = p.decode wanted :=
    fun a eq => (p.recover a).symm.trans (congrArg p.decode eq)
  cases out with
  | rows r | permitted r =>
    have h := (RowDelivery.examples_correct p.project stop (p.decode wanted) s r).map_list
      p.rows id inj reflect
    rw [Functor.map_map] at h
    exact h
  | oneOf rs =>
    have h := (RowDelivery.choices_correct permits p.project stop (p.decode wanted) s rs).map_list
      p.rows id inj reflect
    have compose (src : ND (List ResultRow)) :
        (fun z : RowDelivery α × S => (p.rows z.1, id z.2)) <$>
          ((fun xs => (RowDelivery.observe p.project stop xs, s)) <$> src) =
          ((fun xs => (p.rows (RowDelivery.observe p.project stop xs), s)) <$> src) :=
      Functor.map_map _ _ _
    rw [compose (Output.Permits permits (.oneOf rs))] at h
    exact h
  | done n | error n | unmodeled n =>
    simp only [examples, sampled, meaning, List.mem_singleton, List.not_mem_nil]
    exact Representatives.refl _ _

/-- For every projection, stop, fixed successor, predicate and output,
{name}`meaning` on {name}`sampled` implies the full descriptor meaning.
An unmodeled output or empty choice has no samples and requires
no witnesses. No converse is required for predicate alternatives.
Proof sketch: for a predicate result the explicit sample is the left
alternative of {name}`Output.Permits`. All other descriptors are unchanged. -/
theorem sampled_sound (p : ReplyProjection α β) (stop : Option Nat)
    (s : S) (permits : Bags.Ranked ResultRow → Prop) (out : Output) :
    p.meaning stop s permits (sampled out) ≤ p.meaning stop s permits out := by
  cases out with
  | permitted r =>
    rintro pair ⟨xs, valid, eq⟩
    refine ⟨xs, ?_, eq⟩
    change r.arrange xs ∨ _
    exact Or.inl valid
  | _ => exact ND.le_refl _

/-- For every output satisfying {name}`listed`, {name}`sampled` preserves the descriptor.
The theorem makes no claim for gaps or predicate results.
Proof sketch: eliminate the two unlisted constructors. -/
theorem sampled_listed {out : Output} (full : listed out = true) : sampled out = out := by
  cases out <;> first | rfl | contradiction

end Belay.Sqlite.Model.ReplyProjection
