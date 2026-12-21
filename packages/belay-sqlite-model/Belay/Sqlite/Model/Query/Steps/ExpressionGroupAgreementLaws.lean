module

import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Expressions.ExprCongruenceLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.Summation
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.GroupInputsLaws

public section

set_option doc.verso true

/-! A group uses the reads on its member rows and on the empty row. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Two contexts agree on a row if their statement bindings and aggregate slots agree
and each index supplies the same run on this row. Other rows impose no condition. -/
def EvalContext.AgreesAt (a b : EvalContext) (row : List Value) : Prop :=
  a.clock = b.clock ∧ a.parameters = b.parameters ∧ a.counters = b.counters ∧
  a.aggregates = b.aggregates ∧ ∀ i, a.subqueries i row = b.subqueries i row

/-- Every expression gives the same value and JSON tag on a row on which its contexts
agree. The primitive reads required by {name}`Expr.evaluate_congr` all agree there. -/
theorem EvalContext.AgreesAt.eval {a b : EvalContext} {row : List Value}
    (h : a.AgreesAt b row) (e : Expr) :
    e.eval a row = e.eval b row ∧ e.givesJson a row = e.givesJson b row := by
  exact Expr.eval_of_same_reads h e

/-- Giving both contexts the same values for the aggregate calls preserves agreement on
each row. The slots depend only on those values and the query. -/
theorem EvalContext.AgreesAt.readers {a b : EvalContext} {row : List Value}
    (h : a.AgreesAt b row) (q : Query) (vs : List Value) :
    (q.readersContext a vs).AgreesAt (q.readersContext b vs) row := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨h₁,h₂,h₃, rfl, h₅⟩

/-- On any arrangement of input rows, an aggregate gives the same value if its
contexts agree on every row of that arrangement. Each aggregate maps or filters that
list by the values and JSON tags of its operands. -/
theorem Aggregate.eval_agrees {a b : EvalContext} (call : Aggregate)
    (rows : List (List Value)) (choice : CallChoice)
    (agree : ∀ row ∈ choice.arrange rows, a.AgreesAt b row) :
    call.eval a rows choice = call.eval b rows choice := by
  have mapped {α : Type} (f g : List Value → α)
      (eq : ∀ row ∈ choice.arrange rows, f row = g row) :
      (choice.arrange rows).map f = (choice.arrange rows).map g := List.map_congr_left eq
  have vals (e : Expr) := mapped (e.eval a) (e.eval b) fun r hr => ((agree r hr).eval e).1
  cases call <;> simp only [Aggregate.eval, vals] <;> congr 1
  all_goals first
    | apply congrArg Int.ofNat
      apply congrArg List.length
      apply List.filter_congr
      intro r hr
      simp [((agree r hr).eval _).1]
    | congr 1
      apply mapped
      intro r hr
      simp [fun e => ((agree r hr).eval e).1, fun e => ((agree r hr).eval e).2]
    | apply mapped
      intro r hr
      simp [fun e => ((agree r hr).eval e).1]

/-- Every value permitted by an aggregate on a bag is also permitted when the contexts
agree on its rows. Extremum classes read a mapped bag. Every other call uses an
arrangement of the same bag. -/
theorem callMeaning_agrees {a b : EvalContext} (call : Aggregate) (rows : Bag (List Value))
    (h : ∀ row ∈ rows, a.AgreesAt b row) {v : Value} (hv : callMeaning a call rows v) :
    callMeaning b call rows v := by
  have mapped (e : Expr) := rows.map_congr_mem (f := e.eval a) (g := e.eval b)
    fun r hr => ((h r hr).eval e).1
  cases call <;> simp only [callMeaning, Bag.aggregate_iff, Bag.arrange_iff] at hv ⊢
  all_goals first
    | simpa only [mapped] using hv
    | obtain ⟨xs, hx, rfl⟩ := hv
      refine ⟨xs, hx, ?_⟩
      apply Aggregate.eval_agrees
      intro r hr
      rw [← hx] at h
      exact h r hr

/-- A row reader depends only on the group members and, when there are none, its
empty input. Apply the two cases in the definition of {name}`readerMeaning`. -/
theorem readerMeaning_congr {α β} {f g : α → β} (b : Bag α) (empty : α)
    (same : ∀ x ∈ b, f x = g x) (fallback : f empty = g empty) :
    readerMeaning empty f b = readerMeaning empty g b := by
  apply ND.ext
  intro y
  simp only [readerMeaning, fallback]
  constructor <;> rintro (⟨x, hx, rfl⟩ | h)
  · exact Or.inl ⟨x, hx, same x hx⟩
  · exact Or.inr h
  · exact Or.inl ⟨x, hx, (same x hx).symm⟩
  · exact Or.inr h

/-- Two contexts agree in the opposite order on the same row. Reverse the equalities. -/
theorem EvalContext.AgreesAt.symm {a b : EvalContext} {r : List Value} (h : a.AgreesAt b r) :
    b.AgreesAt a r :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun i => (h.2.2.2.2 i).symm⟩

/-- A group's record relation is the same in contexts that agree on every group row
and the empty row. Preserve each aggregate value, then each reader in the scope of
those values. This includes the HAVING decision on an empty group. -/
theorem Query.groupMeaning_congr (q : Query) {a b : EvalContext} (rows : Bag (List Value))
    (h : ∀ row ∈ rows, a.AgreesAt b row) (empty : a.AgreesAt b []) :
    q.groupMeaning a rows = q.groupMeaning b rows := by
  have calls (call : Aggregate) : callMeaning a call rows = callMeaning b call rows :=
    ND.ext fun _ => ⟨callMeaning_agrees call rows h,
      callMeaning_agrees call rows fun r hr => (h r hr).symm⟩
  have reader (vs : List Value) (e : Expr) {β} (project : Value → β) :
      readerMeaning [] (fun r => project (e.eval (q.readersContext a vs) r)) rows =
        readerMeaning [] (fun r => project (e.eval (q.readersContext b vs) r)) rows :=
    readerMeaning_congr rows [] (fun r hr => congrArg project (((h r hr).readers q vs).eval e).1)
      (congrArg project ((empty.readers q vs).eval e).1)
  have column (vs) (col : Output) : columnMeaning a (q.readersContext a vs) rows col =
      columnMeaning b (q.readersContext b vs) rows col := by
    cases col with
    | scalar e => exact reader vs e id
    | aggregate call => exact calls call
  have term (vs) (t : SortTerm) : termMeaning (q.readersContext a vs) rows t =
      termMeaning (q.readersContext b vs) rows t := by
    unfold termMeaning
    split <;> first | exact reader vs _ id | rfl
  have having (vs) : havingMeaning (q.readersContext a vs) rows q.having =
      havingMeaning (q.readersContext b vs) rows q.having := by
    cases q.having <;> first | exact reader vs _ truthy | rfl
  simp only [groupMeaning, calls, column, term, having]

end Belay.Sqlite.Model.Resolved
