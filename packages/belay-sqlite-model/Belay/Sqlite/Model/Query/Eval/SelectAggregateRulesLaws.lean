module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectGroupLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.GroupRow
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults

public section

set_option doc.verso true

/-! The rules of the {lit}`aggregate` and {lit}`having` phases of a query (ADR 0027, D1): the
records of an aggregate query ({name}`Belay.Sqlite.Model.Resolved.records`) are the records of its
groups ({lit}`Query.groupRecord`) that {lit}`HAVING` keeps ({lit}`Query.keepsGroup`), in the order of the groups. So an aggregate
query without {lit}`GROUP BY` and {lit}`HAVING` has exactly one record, also over no row, and a
grouped query over no row has none. {lit}`HAVING` reads the row of the group
({name}`Belay.Sqlite.Model.Resolved.Query.groupRow`), which is the model's row: where SQLite's plan
decides the row of a group, native SQLite can read another row. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every decidable property, function and list: mapping each item to an optional value that is
present when the item has the property is the same as keeping the items with the property and mapping
each kept item. Proof sketch: induction on the items, by cases on the property. -/
theorem filterMap_ite_eq_map_filter {α β : Type} (keep : α → Prop) [DecidablePred keep] (make : α → β)
    (items : List α) :
    items.filterMap (fun item => if keep item then some (make item) else none) =
      (items.filter fun item => decide (keep item)).map make := by
  induction items with
  | nil => rfl
  | cons item rest ih => by_cases kept : keep item <;> simp [kept, ih]

/-- HAVING condition rule: for every context, query with the {lit}`HAVING` condition
{lit}`condition`, group and choices of the group, the query keeps the group
({name}`Query.keepsGroup`) exactly when the condition is true ({name}`truthy`) over the row that the
choices give for {lit}`HAVING` ({name}`GroupCertificate.havingRowOr` of the row of the group) in the
context of the group. With the default choices it is the row of the group. The equation is a proved
one, so the simplifier can rewrite with it without a definitional step that the kernel must unfold.
Proof sketch: with the premise, {name}`Query.keepsGroup` reads the one condition. -/
theorem Query.keepsGroup_of_having (context : EvalContext) {query : Query} {condition : Expr}
    (present : query.having = some condition) (group : List (List Value))
    (choice : GroupCertificate := {}) :
    query.keepsGroup context group choice =
      truthy (condition.eval (query.groupContext context group choice)
        (choice.havingRowOr (query.groupRow context group))) := by
  simp only [Query.keepsGroup, present, Option.all_some]

/-- Aggregate records rule: for every context, aggregate query and rows, the records of the query
are the records of its groups ({name}`queryGroups`) that {lit}`HAVING` keeps
({name}`Query.keepsGroup`), each made by {name}`Query.groupRecord`, in the order of the groups.
Proof sketch: the aggregate branch of {name}`records` is a filter-map over the groups, which is a
filter followed by a map; induction on the groups. -/
theorem records_aggregate (context : EvalContext) {query : Query} (aggregate : query.aggregate = true)
    (rows : List (List Value)) :
    records context query rows =
      ((queryGroups context query rows).filter (query.keepsGroup context)).map (query.groupRecord context) := by
  unfold records
  simp only [aggregate, ite_true, BlockCertificate.group_default]
  exact (filterMap_ite_eq_map_filter (fun group => query.keepsGroup context group = true)
    (query.groupRecord context) _).trans (by simp only [Bool.decide_eq_true])

/-- HAVING rule: for every context, aggregate query, rows and record, the record is a record of the
query exactly when some group of the query keeps it: a group of {name}`queryGroups` that
{lit}`HAVING` keeps ({name}`Query.keepsGroup`) and whose record ({name}`Query.groupRecord`) is the
record. Proof sketch: {name}`records_aggregate` and the members of a filter and a map. -/
theorem mem_records_aggregate (context : EvalContext) {query : Query} (aggregate : query.aggregate = true)
    (rows : List (List Value)) (record : Record) :
    record ∈ records context query rows ↔
      ∃ group ∈ queryGroups context query rows, query.keepsGroup context group = true ∧
        query.groupRecord context group = record := by
  rw [records_aggregate context aggregate]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨group, ⟨member, keeps⟩, rfl⟩
    exact ⟨group, member, keeps, rfl⟩
  · rintro ⟨group, member, keeps, rfl⟩
    exact ⟨group, ⟨member, keeps⟩, rfl⟩

/-- One-row rule: for every context, aggregate query without {lit}`GROUP BY` and without
{lit}`HAVING`, and rows, the query has exactly one record: the record of all the rows as one group
({name}`Query.groupRecord`). This holds also when there is no row: {lit}`SELECT count(*) FROM t`
over an empty table has one record, with the count 0. Proof sketch: {name}`records_aggregate` with
the one group of {name}`queryGroups_ungrouped`, which {lit}`HAVING` keeps. -/
theorem records_ungrouped (context : EvalContext) {query : Query} (aggregate : query.aggregate = true)
    (ungrouped : query.groupBy = []) (noHaving : query.having = none) (rows : List (List Value)) :
    records context query rows = [query.groupRecord context rows] := by
  rw [records_aggregate context aggregate, queryGroups_ungrouped context ungrouped]
  simp [Query.keepsGroup, noHaving]

end Belay.Sqlite.Model.Resolved
