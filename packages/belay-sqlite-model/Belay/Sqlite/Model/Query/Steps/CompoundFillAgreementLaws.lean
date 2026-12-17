module

import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Steps.CompoundPrefixesLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRun

public section

set_option doc.verso true

/-! Agreement on the operands that fill a compound query window. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- A definite reference ending fixes the actual ending. An uncertain reference
ending imposes no condition. -/
def RunEnd.Refines (ref actual : RunEnd) : Prop := ref ≠ .may → actual = ref

/-- For every pair of endings related by refinement, materializing the two operands
preserves refinement. Every uncertainty stays uncertain in a temporary table. -/
theorem RunEnd.Refines.table {ref actual : RunEnd} (h : ref.Refines actual) :
    ref.intoTable.Refines actual.intoTable := by
  intro known
  have definite : ref ≠ .may := by rintro rfl; exact known rfl
  rw [h definite]

/-- The two temporary-table states satisfy both conditions.

* When the reference ending is definite, the actual state has the same ending.
* When the reference ending is successful, every subsequent prefix has the same bag.
  All other reference endings impose no requirement on the rows. -/
def FillAgrees (cols : List Collation) (a b : Nat → List (List Value)) (choose : OperandChoices)
    (tail : List (CompoundOperator × Nat)) (actual ref : List (List Value) × RunEnd) : Prop :=
  ref.2.Refines actual.2 ∧ (ref.2 = .done → PrefixBags cols a b choose tail actual.1 ref.1)

/-- Assume each definite reference operand ending fixes its actual ending, and the two
starting states satisfy {name}`FillAgrees` for the whole operator list. After materializing
its first part with the respective choices, the resulting states satisfy {name}`FillAgrees`
for the suffix. Induct on the first part. A stopped state keeps its ending. An empty-left
skip gives the empty rows of its full set operation. Each executed operator advances the
prefix condition by one step. -/
theorem fill_agrees (actual ref : EvalContext) (cmp : Compound) (outer : List Value)
    (choose : OperandChoices) (before tail : List (CompoundOperator × Nat))
    (sa sb : List (List Value) × RunEnd)
    (ends : ∀ i, (ref.subqueries i outer).ending.Refines (actual.subqueries i outer).ending)
    (start : FillAgrees cmp.collations (fun i => (actual.subqueries i outer).rows)
      (fun i => (ref.subqueries i outer).rows) choose (before ++ tail) sa sb) :
    FillAgrees cmp.collations (fun i => (actual.subqueries i outer).rows)
      (fun i => (ref.subqueries i outer).rows) choose tail
      (fillSteps actual cmp outer sa before choose) (fillSteps ref cmp outer sb before) := by
  induction before generalizing sa sb with
  | nil => exact start
  | cons step rest ih =>
    obtain ⟨op,i⟩ := step
    obtain ⟨la,ea⟩ := sa
    obtain ⟨lb,eb⟩ := sb
    obtain ⟨refines, aligned⟩ := start
    change RunEnd.Refines eb ea at refines
    change (eb = .done → _ ) at aligned
    apply ih
    cases eb with
    | may => exact ⟨fun no => False.elim (no rfl), fun nope => by cases nope⟩
    | mismatch | function | overflow _ =>
      have eq := refines (by simp)
      subst ea
      exact ⟨fun _ => rfl, fun nope => by cases nope⟩
    | done =>
      have eq := refines (by simp)
      subst ea
      have ⟨perm,next⟩ := aligned rfl
      have empty : la.isEmpty = lb.isEmpty := by
        cases la <;> cases lb <;> simp_all
      have follow := (ends i).table
      cases op with
      | unionAll | union => exact ⟨follow, fun _ => next⟩
      | intersect | except =>
        by_cases short : lb.isEmpty
        · have refNil := List.isEmpty_iff.mp short
          subst lb
          have actNil := List.Perm.nil_eq perm.symm
          change [] = la at actNil
          subst la
          dsimp only [Prod.fst] at next
          have perm := next.start
          change List.Perm _ [] at perm
          have zero := List.Perm.nil_eq perm.symm
          rw [← zero] at next
          exact ⟨fun _ => rfl, fun _ => next⟩
        · simp only [FillAgrees, empty, short, Bool.false_eq_true, ↓reduceIte]
          exact ⟨follow, fun _ => next⟩

end Belay.Sqlite.Model.Resolved
