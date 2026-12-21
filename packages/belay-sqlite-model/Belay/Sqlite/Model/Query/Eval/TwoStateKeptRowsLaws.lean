module

import Belay.Sqlite.Model.Expressions.IntegerCompareLaws
import Belay.Sqlite.Model.Expressions.ExprEvalLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.CompoundRows

import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
import all Belay.Sqlite.Model.Query.Eval.PlainInsertRowsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.TwoStateNotExistsExceptLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.TwoStateNotExistsExceptLaws

public section

set_option doc.verso true

/-! Membership and inclusion of initial and current rows. -/

namespace Belay.Sqlite.Model

/-- For every context, rows, condition and columns, a row is a result of the first term exactly when the output of a
source row that the condition keeps. In plain words: the term outputs the columns of the rows with a true condition.
Proof sketch: the rows of a simple query are the output rows of the rows that {lit}`WHERE` keeps
({name}`Resolved.Query.results_plain_unordered`). -/
theorem Resolved.initialTerm_mem_results (position : Nat) (condition : Resolved.Expr) (columns : List Resolved.Expr)
    (names : List String) (context : Resolved.EvalContext) (rows : List (List Value)) (output : List Value) :
    output ∈ (Resolved.initialTerm position condition columns names).results context rows ↔
      ∃ row ∈ rows, Resolved.truthy (condition.eval context row) = true ∧ output = columns.map (·.eval context row) := by
  unfold Resolved.initialTerm
  rw [Resolved.Query.simple_eq, Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
  simp only [List.mem_map, Resolved.mem_filtered, Resolved.Query.rowOutput, Option.all_some]
  constructor
  · rintro ⟨row, ⟨member, kept⟩, rfl⟩
    exact ⟨row, member, kept, by simp [Function.comp_def]⟩
  · rintro ⟨row, member, kept, rfl⟩
    exact ⟨row, ⟨member, kept⟩, by simp [Function.comp_def]⟩

/-- For every context, rows and columns, a row is a result of the second term exactly when it is the output of a source
row. In plain words: the term outputs the columns of every row. Proof sketch: as
{name}`Resolved.initialTerm_mem_results`, without a condition. -/
theorem Resolved.currentTerm_mem_results (position : Nat) (columns : List Resolved.Expr) (names : List String)
    (context : Resolved.EvalContext) (rows : List (List Value)) (output : List Value) :
    output ∈ (Resolved.currentTerm position columns names).results context rows ↔
      ∃ row ∈ rows, output = columns.map (·.eval context row) := by
  unfold Resolved.currentTerm
  rw [Resolved.Query.simple_eq, Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
  simp only [List.mem_map, Resolved.mem_filtered, Resolved.Query.rowOutput, Option.all_none,
    and_true]
  constructor
  · rintro ⟨row, member, rfl⟩
    exact ⟨row, member, by simp [Function.comp_def]⟩
  · rintro ⟨row, member, rfl⟩
    exact ⟨row, member, by simp [Function.comp_def]⟩

/-- For any two input row lists, if every row kept by the condition in the first list
occurs in the second, each output of {name}`Resolved.initialTerm` occurs in the results
of {name}`Resolved.currentTerm` with the same columns and evaluation context.
Proof sketch: use the same input row as the witness for both projections. -/
theorem Resolved.project_selected_subset {before after : List (List Value)} {pos : Nat}
    {condition : Resolved.Expr} {columns : List Resolved.Expr} {names : List String} {ctx : Resolved.EvalContext}
    (survive : before.filter (conditionKeeps (some condition) ctx) ⊆ after) :
    (initialTerm pos condition columns names).results ctx before ⊆
      (currentTerm pos columns names).results ctx after := by
  intro output member
  obtain ⟨cells, scanned, kept, rfl⟩ := (initialTerm_mem_results ..).mp member
  exact (currentTerm_mem_results ..).mpr ⟨cells, survive (List.mem_filter.mpr ⟨scanned, kept⟩), rfl⟩

/-- For every table with distinct rowids whose rowid alias is the first column, every context, condition, and columns
and collations that both start with the first column: no two results of the first term over the table compare equal
unless they are the same list. In plain words: equal keys mean the same row. Proof sketch: the first cell of a row
is its rowid ({name}`Row.Aliased`), so two results that compare equal in the first cell come from rows with
the same rowid, which are one row ({name}`Table.RowidsDistinct.row_eq`). -/
theorem Resolved.notExistsExcept_identical (position : Nat) (condition : Resolved.Expr) (first : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (collation : Collation) (collations : List Collation)
    (table : Table) (context : Resolved.EvalContext) (distinct : table.RowidsDistinct) (aliased : table.RowsAliased)
    (alias : table.shape.rowidAlias = some 0) (firstColumn : first = .column 0) :
    Resolved.equalRowsIdentical (collation :: collations)
      ((Resolved.initialTerm position condition (first :: columns) names).results context (Resolved.sourceRows table)) =
      true := by
  unfold Resolved.equalRowsIdentical
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  intro left leftMember right rightMember
  by_cases same : Resolved.sameOutput (collation :: collations) left right = true
  · right
    obtain ⟨leftCells, leftScanned, -, rfl⟩ := (Resolved.initialTerm_mem_results _ _ _ _ _ _ _).1 leftMember
    obtain ⟨rightCells, rightScanned, -, rfl⟩ := (Resolved.initialTerm_mem_results _ _ _ _ _ _ _).1 rightMember
    obtain ⟨leftRow, leftIn, rfl⟩ := (mem_sourceRows_iff table leftCells).1 leftScanned
    obtain ⟨rightRow, rightIn, rfl⟩ := (mem_sourceRows_iff table rightCells).1 rightScanned
    simp only [Table.RowsAliased_iff_forall, Row.Aliased_iff] at aliased
    have leftKey := aliased leftRow leftIn 0 alias
    have rightKey := aliased rightRow rightIn 0 alias
    have compared : collation.compare (leftRow.values.getD 0 .null) (rightRow.values.getD 0 .null) = .eq := by
      unfold Resolved.sameOutput at same
      simp only [Bool.and_eq_true, List.all_eq_true] at same
      have head := same.2 (collation, leftRow.values.getD 0 .null, rightRow.values.getD 0 .null) (by
        simp [firstColumn, Resolved.Expr.eval_column])
      simpa using head
    simp only [List.getD_eq_getElem?_getD, leftKey, rightKey, Option.getD_some,
      Collation.compare_integer, Int.compare_eq_eq] at compared
    have sameRow : leftRow = rightRow := distinct.row_eq leftIn rightIn compared
    rw [sameRow]
  · left
    simpa using same

end Belay.Sqlite.Model
