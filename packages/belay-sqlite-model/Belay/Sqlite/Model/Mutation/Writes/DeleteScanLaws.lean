module

public import Belay.Sqlite.Model.Mutation.Writes.RowDelete
public import Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
public import Belay.Sqlite.Model.Bags.RowFilterLaws
import all Belay.Sqlite.Model.Mutation.Writes.RowDelete
import all Belay.Sqlite.Model.Mutation.Writes.RowUpdate
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Query.Eval.PlainScanLaws
import Belay.Sqlite.Model.Query.Eval.QueryLaws

public section

set_option doc.verso true

/-! The rows retained by DELETE and the predicates whose selected rows survive it
(ADR 0017, S6). -/

namespace Belay.Sqlite.Model

/-- DELETE preserves the order of surviving rows. Proof sketch: the implementation
filters the original rows, so the result is a sublist. -/
theorem LiteralData.deleted_rows_sublist (context : Resolved.EvalContext) (table : Table)
    (filter : Option Resolved.Expr) : (deleted context table filter).rows.Sublist table.rows := by
  unfold deleted
  exact List.filter_sublist


/-- For every table, evaluation context and optional DELETE predicate, scanning the table
produced by {name}`LiteralData.deleted` gives a permutation of the original rows for which
{name}`Resolved.conditionKeeps` is false. A false or NULL predicate keeps that row in the table.
Omitting the predicate deletes every row. Proof sketch: project the row values in
{name}`Table.scan_filterRows` and move the filter through that projection. -/
theorem Resolved.sourceRows_deleted (table : Table) (ctx : Resolved.EvalContext) (p : Option Resolved.Expr) :
    (sourceRows (LiteralData.deleted ctx table p)).Perm
      ((sourceRows table).filter fun row => !(conditionKeeps p ctx row)) := by
  simpa only [sourceRows_eq, List.filter_map, Function.comp_def, conditionKeeps_eq,
    LiteralData.selected, LiteralData.deleted, Table.filterRows_eq] using
    (table.scan_filterRows (fun r => !LiteralData.selected ctx p r)).map Row.values

/-- For every table, keep predicate, context and optional DELETE filter, every value in the
original scan for which the keep predicate is true occurs after the delete exactly when the keep
predicate and the DELETE filter are disjoint on that scan ({name}`RowFilter.DisjointOn`).
With no DELETE filter, this requires the keep predicate to be false for all rows in the scan.
Proof sketch: {name}`Resolved.sourceRows_deleted`
turns membership after the delete into membership in the filtered scan. -/
theorem Resolved.selected_subset_deleted_iff {table : Table} {ctx : Resolved.EvalContext}
    {filter : Option Resolved.Expr} {keep : List Value → Bool} :
    (sourceRows table).filter keep ⊆ sourceRows (LiteralData.deleted ctx table filter) ↔
      RowFilter.DisjointOn (sourceRows table) keep (conditionKeeps filter ctx) := by
  rw [RowFilter.disjointOn_iff_impliesOn_complement, RowFilter.impliesOn_iff_subset]
  exact forall_congr' fun _ => imp_congr_right fun _ => (sourceRows_deleted table ctx filter).mem_iff

end Belay.Sqlite.Model
