module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.KeyedEntriesLaws
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.GroupRow
public import Belay.Sqlite.Model.Query.Steps.GroupCertain

public section

set_option doc.verso true

/-! A group has separate rows for its result columns, sort expressions and HAVING condition. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

variable {α β : Type}

/-- The values that a reader permits on a bag of rows: the value of {lit}`read` on a row of the
bag, or on the row {lit}`empty` when the bag has no row. -/
def readerMeaning (empty : α) (read : α → β) (bag : Bag α) : ND β :=
  fun value => (∃ row ∈ bag, value = read row) ∨ ((∀ row, row ∉ bag) ∧ value = read empty)

/-- The row {lit}`fallback rows` is a row of {lit}`rows`, or {lit}`rows` is empty and the row is
{lit}`empty`, for each list {lit}`rows`. -/
def FallbackInRows (fallback : List α → α) (empty : α) : Prop :=
  ∀ rows, fallback rows ∈ rows ∨ (rows = [] ∧ fallback rows = empty)

/-- The choice of a result column: the choice of an aggregate column, and the row of a scalar
column. Each column reads only its part. -/
abbrev ColumnChoice := CallChoice × Option (List Value)

/-- The sort values of a group: the value of each {lit}`ORDER BY` term in {lit}`values`, or for a
term that names a result column the value of that column in {lit}`output`. -/
def Query.sortValues (query : Query) (output values : List Value) : List Value :=
  List.zipWith (fun (term : SortTerm × Nat) value => match term.1.key with
    | .expression _ => value
    | .output position => output.getD position .null) query.orderBy.zipIdx values

/-- The result of the readers of a group: the record of the result row {lit}`output` with its
sort values, when {lit}`keep` is true, else {lean}`(none : Option Record)`. -/
def Query.readersOutcome (query : Query) (parts : (List Value × List Value) × Bool) :
    Option Record :=
  if parts.2 then some (parts.1.1, query.sortValues parts.1.1 parts.1.2) else none

/-- The record of a group with the certificate {lit}`choice`: its record
({name}`Query.groupRecord`) when {lit}`HAVING` keeps the group ({name}`Query.keepsGroup`), else
{lean}`(none : Option Record)`. -/
def Query.groupOutcome (context : EvalContext) (query : Query) (group : GroupRows)
    (choice : GroupCertificate) : Option Record :=
  if query.keepsGroup context group choice then some (query.groupRecord context group choice)
  else none

/-- The call entry of a result column with its choice: the call part for an aggregate column. -/
def columnCallEntry : (Output × Nat) × ColumnChoice → Option CallChoice
  | ((.aggregate _, _), choice) => some choice.1
  | ((.scalar _, _), _) => none

/-- The row entry of a result column with its choice: the row part for a scalar column. -/
def columnRowEntry : (Output × Nat) × ColumnChoice → Option (List Value)
  | ((.scalar _, _), choice) => choice.2
  | ((.aggregate _, _), _) => none

/-- The row entry of an {lit}`ORDER BY` term with its choice: the row for an expression key. -/
def termRowEntry : (SortTerm × Nat) × Option (List Value) → Option (List Value)
  | (({ key := .expression _, .. }, _), row) => row
  | (({ key := .output _, .. }, _), _) => none

/-- For each context, query and function {lit}`value` of the calls: the context of the readers
for the values of the calls of {name}`Query.groupCalls` under {lit}`value` is the context with
the value of each call of {lit}`Query.aggregates` under {lit}`value`. Proof sketch: each call of
the query is a call of {name}`Query.groupCalls` ({name}`List.mem_eraseDups`), and the lookup of
a key in the pairs of the keys with their values gives its value ({name}`lookup_zip_map`). -/
theorem readersContext_map (context : EvalContext) (query : Query) (value : Aggregate → Value) :
    query.readersContext context (query.groupCalls.map value) =
      { context with aggregates := query.aggregates.map value } := by
  unfold Query.readersContext
  congr 1
  refine List.map_congr_left fun call member => ?_
  have inCalls : call ∈ query.groupCalls := List.mem_eraseDups.mpr member
  rw [lookup_zip_map value inCalls]
  rfl

/-- For each list of rows: its first row is a row of the list, or the list is empty and the row
is the empty row.
Proof sketch: by cases on the rows. -/
theorem headD_inRows : FallbackInRows (fun rows : GroupRows => rows.headD []) [] := by
  intro rows
  cases rows <;> simp

/-- For each context and query: the row of the evaluator for a group ({name}`Query.groupRow`) is
a row of the group, or the group is empty and the row is the empty row. Proof sketch: the
deciding row is a row that {name}`List.find?` gives, the last row or the first row. -/
theorem groupRow_inRows (context : EvalContext) (query : Query) :
    FallbackInRows (query.groupRow context) [] := by
  intro rows
  have last : rows.getLastD [] ∈ rows ∨ (rows = [] ∧ rows.getLastD [] = []) := by
    rcases List.eq_nil_or_concat rows with rfl | ⟨init, row, rfl⟩ <;> simp
  unfold Query.groupRow
  split
  · unfold Aggregate.decidingRow
    split
    all_goals try dsimp only
    all_goals first
      | exact headD_inRows rows
      | (split
         · exact last
         · cases found : List.find? _ rows with
           | none => exact headD_inRows rows
           | some row => exact .inl (List.mem_of_find?_eq_some found))
  · exact headD_inRows rows

/-- For each context, query and position: the row of the evaluator for the scalar result column
at the position ({name}`Query.columnFallback`) is a row of the group, or the group is empty and
the row is the empty row.
Proof sketch: the fallback is the first row or the row of the group, and each is in the rows. -/
theorem columnFallback_inRows (context : EvalContext) (query : Query) (index : Nat) :
    FallbackInRows (query.columnFallback context index) [] := by
  intro rows
  unfold Query.columnFallback
  split
  · exact headD_inRows rows
  · exact groupRow_inRows context query rows

end Belay.Sqlite.Model.Resolved
