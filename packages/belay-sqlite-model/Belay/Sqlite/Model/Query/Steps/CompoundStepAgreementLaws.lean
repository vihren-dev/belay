module

import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Steps.CompoundFillAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundPrefixesLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.CompoundRun
public import Belay.Sqlite.Model.Query.Steps.CompoundFillAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.CompoundPrefixesLaws

public section

set_option doc.verso true

/-! How agreement on each operand determines the end of one compound step. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Suppose each definite reference ending fixes the actual operand ending and its
row bag. Then every definite reference ending for a direct chain fixes the actual ending.
Induct over its indices. A full window skips the rest, and equal row counts give the same
next window after success. -/
theorem direct_refines (actual ref : EvalContext) (outer : List Value) (count : WindowCount)
    (indices : List Nat)
    (rows : ∀ i, (ref.subqueries i outer).ending ≠ .may →
      (actual.subqueries i outer).rows.Perm (ref.subqueries i outer).rows)
    (ends : ∀ i, (ref.subqueries i outer).ending.Refines (actual.subqueries i outer).ending) :
    (directTerms ref outer count indices).Refines (directTerms actual outer count indices) := by
  induction indices generalizing count with
  | nil => exact fun _ => rfl
  | cons i tail ih =>
    simp only [directTerms]
    split
    · exact fun _ => rfl
    have le := ends i
    cases h : (ref.subqueries i outer).ending with
    | may => exact fun no => False.elim (no rfl)
    | done | function | mismatch | overflow _ =>
      have actualEnd := le (by rw [h]; simp)
      rw [actualEnd, h, (rows i (by simp [h])).length_eq]
      split <;> first | exact ih _ | exact fun _ => rfl

/-- The window and right-operand branch of {name}`stepEnd` after the left table fills.
The continuation supplies the ending of the direct tail for the remaining window. -/
private def finishStep (window : Option WindowCount) (early : Bool) (right : RunEnd)
    (n : Nat) (tail : WindowCount → RunEnd) : RunEnd :=
  match window with
  | none => if early || right == .done then .mismatch else right
  | some count =>
    if early && count.limit == some 0 then .done else if right != .done then right
    else tail (count.after n)

/-- If each definite right ending and each definite continuation ending fixes its actual
counterpart, the final step preserves that agreement for the same window and row count.
Split on the right ending and on when the operator reads the window. -/
private theorem finish_refines (window : Option WindowCount) (early : Bool) (a b : RunEnd)
    (right : b.Refines a) (n : Nat) (actual ref : WindowCount → RunEnd)
    (same : ∀ c, (ref c).Refines (actual c)) :
    (finishStep window early b n ref).Refines (finishStep window early a n actual) := by
  cases b with
  | may =>
    cases window <;> cases early <;> simp [finishStep, RunEnd.Refines]
    split <;> simp_all
  | done | mismatch | function | overflow _ =>
    have eq := right (by simp)
    subst a
    cases window <;> simp only [finishStep]
    all_goals repeat' split
    all_goals
      first | exact fun _ => rfl | exact same _

/-- Suppose every definite reference operand ending fixes its actual ending and row bag.
Suppose also that every combined prefix through the last set operation has the same bag.
Then a definite ending for this step fixes its actual ending. Apply {name}`fill_agrees` to
the earlier operators. Equal left emptiness, equal combined size and the direct-tail law
then fix demand for the final operator. -/
theorem step_refines (actual ref : EvalContext) (cmp : Compound) (outer : List Value)
    (window : Option WindowCount) (op : CompoundOperator) (i : Nat)
    (earlier : List (CompoundOperator × Nat)) (chain : List Nat) (choose : OperandChoices)
    (rows : ∀ i, (ref.subqueries i outer).ending ≠ .may →
      (actual.subqueries i outer).rows.Perm (ref.subqueries i outer).rows)
    (ends : ∀ i, (ref.subqueries i outer).ending.Refines (actual.subqueries i outer).ending)
    (aligned : PrefixBags cmp.collations (fun i => (actual.subqueries i outer).rows)
      (fun i => (ref.subqueries i outer).rows) choose (earlier.reverse ++ [(op,i)])
      (actual.subqueries cmp.first outer).rows (ref.subqueries cmp.first outer).rows) :
    (stepEnd ref cmp outer window op i earlier chain).Refines
      (stepEnd actual cmp outer window op i earlier chain choose) := by
  let start (ctx : EvalContext) := ((ctx.subqueries cmp.first outer).rows,
    (ctx.subqueries cmp.first outer).ending.intoTable)
  have f := fill_agrees actual ref cmp outer choose earlier.reverse [(op,i)] (start actual)
    (start ref) ends ⟨(ends cmp.first).table, fun _ => aligned⟩
  unfold stepEnd
  dsimp only
  generalize ha : fillSteps actual cmp outer (start actual) earlier.reverse choose = la at f ⊢
  generalize hb : fillSteps ref cmp outer (start ref) earlier.reverse = lb at f ⊢
  obtain ⟨la,ea⟩ := la
  obtain ⟨lb,eb⟩ := lb
  obtain ⟨ending,prefixes⟩ := f
  change RunEnd.Refines eb ea at ending
  cases eb with
  | may => exact fun no => False.elim (no rfl)
  | mismatch | function | overflow _ =>
    have eq := ending (by simp)
    subst ea
    cases window <;> exact fun _ => rfl
  | done =>
    have eq := ending (by simp)
    subst ea
    have ⟨left, next⟩ := prefixes rfl
    have length := next.start.length_eq
    dsimp only [Prod.fst] at left length
    have empty : la.isEmpty = lb.isEmpty := by cases la <;> cases lb <;> simp_all
    let early := match op with
      | .intersect => true
      | .unionAll | .union | .except => false
    let rightEnd (ctx : EvalContext) (ls : List (List Value)) : RunEnd :=
      match op with
      | .except | .intersect =>
        if ls.isEmpty then .done else (ctx.subqueries i outer).ending.intoTable
      | .union | .unionAll => (ctx.subqueries i outer).ending.intoTable
    have right : (rightEnd ref lb).Refines (rightEnd actual la) := by
      dsimp only [rightEnd]
      cases op <;> simp only [empty] <;> first
      | exact (ends i).table
      | split <;> first | exact (ends i).table | exact fun _ => rfl
    have final := finish_refines window early _ _ right
      (op.combine cmp.collations lb (ref.subqueries i outer).rows).length
      (fun count => directTerms actual outer count chain)
      (fun count => directTerms ref outer count chain)
      (fun c => direct_refines actual ref outer c chain rows ends)
    rw [length]
    cases op <;> cases window <;> exact final

end Belay.Sqlite.Model.Resolved
