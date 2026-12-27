module
public import Belay.Sqlite.Model.Query.Eval.StepDelivery
import all Belay.Sqlite.Model.Query.Eval.StepDelivery
import Belay.Sqlite.Model.Expressions

public section

set_option doc.verso true

/-! Lift clock demand from individual expressions to one projection. -/

namespace Belay.Sqlite.Model.Resolved.StepProjection

open Belay.Core.Effects

/-- All columns share the question, even with cached expressions.
Compose the single-expression law over the column list, preserving
any earlier ordinary fault. -/
private theorem project_local (p : StepProjection) (ctx : EvalContext) (cells : List Value)
    (a b : StepClock.Source) :
    TimedRow.LocalEval a b (p.project a ctx cells) (p.project b ctx cells) := by
  simp only [project]
  apply TimedRow.LocalEval.mapM
  rintro ⟨site,e⟩
  apply TimedRow.LocalEval.bind (TimedRow.project_local ctx cells p.cached a b site e)
  rintro ⟨value,fault⟩
  split
  · exact .bind (.fault _) fun _ => .ret _
  · exact .ret _

variable (p : StepProjection) (s : StepClock Value) (ctx : EvalContext) (cells : List Value)

/-- For every projection, starting clock, context, cell list and pair
of sources agreeing at {name}`StepClock.question`, {name}`project` gives
identical results, including failures and final clock state. If the
lookups differ, nothing is required.
Proof sketch: apply {name}`project_local` and use agreement also when
the first source lacks a reading. -/
theorem project_eq {a b : StepClock.Source} (same : a s.question = b s.question) :
    p.project a ctx cells s = p.project b ctx cells s := by
  have h := project_local p ctx cells a b s (.inr same)
  cases eq : p.project a ctx cells s with
  | ok pair =>
    rcases pair with ⟨v,t⟩
    rw [eq] at h
    exact h.1.symm
  | error e =>
    cases e with
    | fault => rw [eq] at h; exact h.symm
    | missing => rw [eq] at h; exact (h.2.2 (same.symm.trans h.2.1)).symm

/-- For every projection, starting clock, context, cell list, source
and identifier, if {name}`project` reports that identifier as missing,
it identifies the starting {name}`StepClock.question` and the source
lacks that reading. Any other result imposes no condition.
Proof sketch: apply {name}`project_local` to the same source twice
and inspect the missing case. -/
theorem project_missing {a : StepClock.Source} {id : RequestId}
    (miss : p.project a ctx cells s = .error (.missing id)) :
    id = s.question.id ∧ a s.question = none := by
  have h := project_local p ctx cells a a s (.inr rfl)
  rw [miss] at h
  exact ⟨h.1,h.2.1⟩

/-- For every projection, starting clock, context, cell list and source,
{name}`project` gives the same result as probing with all readings absent
provided that the probe reports no missing identifier. If the probe
reports any missing identifier, nothing is required.
Proof sketch: {name}`project_local` preserves successes and ordinary
faults. The hypothesis excludes the remaining case. -/
theorem project_probe (a : StepClock.Source)
    (complete : ∀ id, p.project (fun _ => none) ctx cells s ≠ .error (.missing id)) :
    p.project a ctx cells s = p.project (fun _ => none) ctx cells s := by
  have h := project_local p ctx cells (fun _ => none) a s (.inl rfl)
  cases eq : p.project (fun _ => none) ctx cells s with
  | ok pair =>
    rcases pair with ⟨v,t⟩
    rw [eq] at h
    exact h.1
  | error e =>
    cases e with
    | fault => rw [eq] at h; exact h
    | missing => exact (complete _ eq).elim

/-- For every projection, starting clock, context, cell list, source,
row and successor clock, if {name}`project` returns that row and clock,
the successor and starting clocks have the same {name}`StepClock.question`.
Any other result imposes no condition.
Proof sketch: apply {name}`project_local` with identical sources and
use its success case. -/
theorem project_question {a : StepClock.Source} {row : List Value} {next : StepClock Value}
    (ok : p.project a ctx cells s = .ok (row, next)) :
    next.question = s.question := by
  have h := project_local p ctx cells a a s (.inr rfl)
  rw [ok] at h
  exact h.2

end Belay.Sqlite.Model.Resolved.StepProjection
