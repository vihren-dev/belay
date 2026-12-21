module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.GroupRow
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.GroupInputsLaws

public section

set_option doc.verso true

/-! The possible values of each group reader are the values of its valid choices. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For any fallback that selects a member or the empty row, reading the bag gives exactly
the values obtained by reading a valid optional row. Proof sketch: use a specified member
for a nonempty bag and the fallback for an empty one. -/
theorem readerMeaning_iff {α β : Type} [BEq α] [LawfulBEq α] {fallback : List α → α}
    {empty : α} (inside : FallbackInRows fallback empty) (read : α → β) (rows : List α) (v : β) :
    readerMeaning empty read (Bag.ofList rows) v ↔ ∃ c : Option α,
      c.all rows.contains = true ∧ v = read (c.getD (fallback rows)) := by
  change (∃ row ∈ Bag.ofList rows, v = read row) ∨
      ((∀ row, row ∉ Bag.ofList rows) ∧ v = read empty) ↔ _
  simp only [Bag.mem_ofList]
  constructor
  · rintro (⟨row, m, rfl⟩ | ⟨none, rfl⟩)
    · exact ⟨some row, by simpa using m, rfl⟩
    · have h := inside rows
      exact ⟨Option.none, rfl, congrArg read (h.resolve_left (none _)).2.symm⟩
  · rintro ⟨_ | row, ok, rfl⟩
    · rcases inside rows with m | ⟨rfl, e⟩
      · exact .inl ⟨_, m, rfl⟩
      · exact .inr ⟨by simp, congrArg read e⟩
    · exact .inl ⟨row, by simpa using ok, rfl⟩

/-- A column choice is valid when the selected row belongs to its group for a scalar
expression, or when the chosen input and member are valid for its aggregate. -/
def validColumn (context : EvalContext) (rows : GroupRows) : Output → ColumnChoice → Bool
  | .scalar _, c => c.2.all rows.contains
  | .aggregate call, c => c.1.valid context rows call

/-- Evaluate a column on its selected row or aggregate input. An absent row uses the
fallback for the column, which includes the deciding extremum when applicable. -/
def readColumn (context : EvalContext) (query : Query) (readers : EvalContext) (rows : GroupRows) :
    Output × Nat → ColumnChoice → Value
  | (.scalar expr, i), c => expr.eval readers (c.2.getD (query.columnFallback context i rows))
  | (.aggregate call, _), c => call.eval context rows c.1

/-- A sort expression can select a member of its group. An output reference needs no row. -/
def validTerm (rows : GroupRows) (term : SortTerm) (c : Option (List Value)) : Bool :=
  match term.key with
  | .expression _ => c.all rows.contains
  | .output _ => c.isNone

/-- Read a sort expression on its chosen row. Output references are filled by
{name}`Query.sortValues` after the columns have been evaluated. -/
def readTerm (context : EvalContext) (query : Query) (readers : EvalContext) (rows : GroupRows)
    (term : SortTerm) (c : Option (List Value)) : Value :=
  match term.key with
  | .expression expr => expr.eval readers (c.getD (query.groupRow context rows))
  | .output _ => .null

/-- With HAVING, an explicit choice must belong to the group. Without HAVING use no row. -/
def validHaving (rows : GroupRows) : Option Expr → Option (List Value) → Bool
  | some _, c => c.all rows.contains
  | none, c => c.isNone

/-- Read HAVING using the chosen row. A group without HAVING is always kept. -/
def readHaving (context : EvalContext) (query : Query) (readers : EvalContext) (rows : GroupRows)
    (c : Option (List Value)) : Bool :=
  query.having.all fun expr => truthy (expr.eval readers (c.getD (query.groupRow context rows)))

/-- Column values permitted on a bag are exactly those read under valid column choices.
Proof sketch: select a row for a scalar or use the aggregate's certificate law. -/
theorem columnMeaning_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (p : Output × Nat) (v : Value) :
    columnMeaning context readers (Bag.ofList rows) p.1 v ↔ ∃ c,
      validColumn context rows p.1 c = true ∧ v = readColumn context query readers rows p c := by
  rcases p with ⟨expr | call, i⟩
  · rw [columnMeaning, readerMeaning_iff (columnFallback_inRows context query i)]
    exact ⟨fun ⟨row, ok, eq⟩ => ⟨({}, row), ok, eq⟩, fun ⟨c, ok, eq⟩ => ⟨c.2, ok, eq⟩⟩
  · rw [columnMeaning, callMeaning_iff]
    exact ⟨fun ⟨c, ok, eq⟩ => ⟨(c, none), ok, eq.symm⟩, fun ⟨c, ok, eq⟩ => ⟨c.1, ok, eq.symm⟩⟩

/-- A sort term permits exactly the values read with its valid choices.
Proof sketch: select a row for an expression or the placeholder for an output reference. -/
theorem termMeaning_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (term : SortTerm) (v : Value) :
    termMeaning readers (Bag.ofList rows) term v ↔ ∃ c, validTerm rows term c = true ∧
      v = readTerm context query readers rows term c := by
  rcases term with ⟨_ | _, _, _⟩
  · exact readerMeaning_iff (groupRow_inRows context query) _ _ _
  · exact ⟨fun e => ⟨none, rfl, e⟩, fun ⟨_, _, e⟩ => e⟩

/-- HAVING permits exactly the decisions read with valid choices.
Proof sketch: use the row law for a condition and the absent choice otherwise. -/
theorem havingMeaning_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (keep : Bool) :
    havingMeaning readers (Bag.ofList rows) query.having keep ↔ ∃ c,
      validHaving rows query.having c = true ∧ keep = readHaving context query readers rows c := by
  unfold readHaving
  cases query.having with
  | some expr => exact readerMeaning_iff (groupRow_inRows context query) _ _ _
  | none => exact ⟨fun e => ⟨none, rfl, e⟩, fun ⟨_, _, e⟩ => e⟩

end Belay.Sqlite.Model.Resolved
