import Belay.Sqlite.Queries.Automation.SqlSelectRule
import Belay.Sqlite.Queries.Evaluation.SelectCatalogExecution
import Belay.Sqlite.Queries.Evaluation.AggregateChoices
import Belay.Sqlite.Queries.Evaluation.HavingCounts

set_option doc.verso true

namespace Belay.Sqlite.Select
open Belay.Sqlite.Model

/-- Sublist-lift rule: for every function, list and sublist of the list's images, some sublist of the
list has the sublist as its images. Proof sketch:
{name}`List.sublist_map_iff`. -/
theorem exists_sublist_map_eq {α β : Type} (f : α → β) {images : List β} {items : List α}
    (sublist : images.Sublist (items.map f)) : ∃ chosen : List α, chosen.Sublist items ∧ images = chosen.map f :=
  List.sublist_map_iff.mp sublist

/-- For every list, keeping the items that pass the test that is always true keeps every item. Proof
sketch: {name}`List.filter_eq_self`. -/
theorem filter_const_true {α : Type} (items : List α) : items.filter (fun _ => true) = items :=
  List.filter_eq_self.mpr fun _ _ => rfl

attribute [sql_select_rule expression] exists_sublist_map_eq Resolved.exists_perm_map_eq
attribute [sql_select_rule aggregate] Resolved.Query.mem_possibleResults_ungrouped
  Resolved.Query.arrange_possibleResults_ungrouped
attribute [sql_select_rule project] Resolved.Query.perm_of_mem_possibleResults_plain
  Resolved.Query.mem_possibleResults_plain
attribute [sql_select_rule order] Resolved.Query.exists_sorted_perm_of_mem_possibleResults
attribute [sql_select_rule window] Resolved.Query.exists_sorted_of_mem_possibleResults_window
  Resolved.Query.length_of_mem_possibleResults Resolved.Query.perm_of_mem_possibleResults
  Resolved.Query.card_toBag_of_mem_possibleResults

/- Keep the class and NULL cases as forward rules. The simplifier rewrites calls with a fixed
value. The group and HAVING phases establish the properties of every arranged count result. -/
attribute [sql_select_rule expression] eval_null_choice min_class max_class
attribute [sql_select_simp] count_of_valid countRows_of_perm sum_value_of_never
  min_eq_of_separates max_eq_of_separates eval_empty_choice sumOrderTest_of_nulls
attribute [sql_select_rule having] keptCounts_of_meaning
attribute [sql_select_rule group] keyCounts_of_meaning KeyPartition.unique_key

/- The same phases for a result that the meaning of a query block permits (`Query.meaningOn`), also
when the query is not listable. `Query.mem_meaningOn_ungrouped` is not a rule: it gives an equation
for the result, and its substitution changes the hypothesis of the meaning, so that each rule would
apply again. Name it as a hint for a goal about the result with no list. -/
attribute [sql_select_rule aggregate] Resolved.Query.arrange_meaningOn_ungrouped
attribute [sql_select_rule project] Resolved.Query.perm_of_meaningOn_plain
  Resolved.Query.mem_meaningOn_plain
attribute [sql_select_rule order] Resolved.Query.exists_sorted_perm_of_meaningOn
attribute [sql_select_rule window] Resolved.Query.exists_sorted_of_meaningOn_window
  Resolved.Query.length_of_meaningOn Resolved.Query.perm_of_meaningOn
  Resolved.Query.card_toBag_of_meaningOn

/- The results of a query: the kept rows, the records, the groups and the order. -/
attribute [sql_select_simp] Resolved.Query.fails Resolved.Query.overflowOutcome
  Resolved.Query.permittedOn_of_plain Resolved.filtered filter_const_true
    Resolved.Query.uniqueRecords
  Resolved.records_plain Resolved.records_aggregate Resolved.filterMap_ite_eq_map_filter Resolved.queryGroups_grouped
  Resolved.Query.keepsGroup_of_having Resolved.Query.groupRecord Resolved.Query.groupContext
  Resolved.GroupCertificate.havingRowOr_default Resolved.GroupCertificate.call_default
  Resolved.GroupCertificate.columnCall_default Resolved.GroupCertificate.columnRow_default
  Resolved.GroupCertificate.orderRow_default Resolved.BlockCertificate.group_default
  Resolved.Query.groupRow_none Resolved.Query.rowOutput_eq Resolved.compareSort Resolved.compareTerm
  Ordering.then_eq List.pairwise_map List.map_map Function.comp_def NotNullCells

/- The values of expressions and aggregates. -/
attribute [sql_select_simp] Resolved.Expr.eval_column Resolved.Expr.eval_literal Resolved.Expr.eval_parameter
  parameterValue Resolved.Expr.eval_compare Resolved.Expr.eval_aggregateValue Resolved.countRows_eval
  Resolved.Aggregate.fails_countRows

/- Comparison, truth and NULL. -/
attribute [sql_select_simp] Resolved.comparisonOperands_none Resolved.comparisonOperands_isNull
  Resolved.truthy_isNot_null Resolved.truthy_apply_ordinary Comparison.holds Collation.compare_integer
  Int.compare_eq_gt Int.compare_beq_gt Int.ofNat_literal_lt_natCast Value.isNull_integer Value.isNull_real
  Value.isNull_text Value.isNull_blob Value.isNull_iff Value.isNull_eq_false_iff

end Belay.Sqlite.Select
