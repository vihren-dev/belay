module

public import Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Bags.CanonicalLaws
import all Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws

public section

set_option doc.verso true

/-! The rules of the {lit}`group` phase of a query (ADR 0027, D1): the groups of an aggregate query
({name}`Belay.Sqlite.Model.Resolved.queryGroups`) are all its rows as one group without
{lit}`GROUP BY`, and otherwise a partition of its rows by the grouping terms: each row is in exactly
one group as often as in the rows, each group has a row, each row of a group has the key of the
group's first row under the terms' collations, and the first rows of two groups have different keys.
Equal keys under a collation do not make equal values: {lit}`'a'` and {lit}`'A'` are one group under
{lit}`NOCASE`. The row from which a group's expressions read is one of its rows. -/

namespace Belay.Sqlite.Model.Resolved

/-- Partition rule: for every context, grouping terms and rows, the groups of the rows
({name}`groups`):
- one after the other, are a permutation of the rows;
- are formed ({name}`GroupsFormed`): each group has a first row, and each later row of the group is
  the same as it ({name}`sameGroup`);
- are apart ({name}`GroupsApart`): the first row of a later group is not the same as the first row
  of an earlier group.

Proof sketch: {name}`groups_eq_fold` and {name}`groupFold_flatten_perm` and
{name}`groupFold_formed_apart` from no groups. -/
theorem groups_partition (context : EvalContext) (terms : List (Expr × Collation)) (rows : List (List Value)) :
    (groups context terms rows).flatten.Perm rows ∧ GroupsFormed (sameGroup context terms) (groups context terms rows) ∧
      GroupsApart (sameGroup context terms) (groups context terms rows) := by
  rw [groups_eq_fold]
  obtain ⟨formed, apart⟩ := groupFold_formed_apart (sameGroup context terms) rows [] (by simp [GroupsFormed])
    (by simp [GroupsApart])
  exact ⟨by simpa using groupFold_flatten_perm (sameGroup context terms) rows [], formed, apart⟩

/-- For every context and grouping terms, the rows of no row have no group. Proof sketch:
{name}`groups` of no row computes to no group. -/
@[simp] theorem groups_nil (context : EvalContext) (terms : List (Expr × Collation)) : groups context terms [] = [] := by
  rfl

/-- Ungrouped rule: for every context, query without {lit}`GROUP BY` terms and rows, the groups of
the query are one group of all the rows, also when there is no row. Proof sketch:
{name}`queryGroups` takes its branch without terms. -/
theorem queryGroups_ungrouped (context : EvalContext) {query : Query} (ungrouped : query.groupBy = [])
    (rows : List (List Value)) : queryGroups context query rows = [rows] := by
  simp [queryGroups, ungrouped]

/-- Grouped rule: for every context, query with {lit}`GROUP BY` terms and rows, the groups of the
query are the groups of the rows by the terms ({name}`groups`). Proof sketch: {name}`queryGroups`
takes its branch with terms. -/
theorem queryGroups_grouped (context : EvalContext) {query : Query} (grouped : query.groupBy ≠ [])
    (rows : List (List Value)) : queryGroups context query rows = groups context query.groupBy rows := by
  simp [queryGroups, List.isEmpty_iff, grouped]

/-- Group-member rule: for every context, query with {lit}`GROUP BY` terms, rows and group of the
query ({name}`queryGroups`), the group has a first row, each later row of the group is the same as
it under the grouping terms ({name}`sameGroup`), and each row of the group is one of the rows. Proof
sketch: {name}`groups_partition`; a member of a group is a member of the flattened groups. -/
theorem mem_queryGroups (context : EvalContext) {query : Query} (grouped : query.groupBy ≠ [])
    {rows group : List (List Value)} (member : group ∈ queryGroups context query rows) :
    (∃ first rest, group = first :: rest ∧ ∀ later ∈ rest, sameGroup context query.groupBy later first = true) ∧
      ∀ row ∈ group, row ∈ rows := by
  rw [queryGroups_grouped context grouped] at member
  obtain ⟨perm, formed, -⟩ := groups_partition context query.groupBy rows
  exact ⟨formed group member, fun row inGroup => perm.subset (List.mem_flatten.mpr ⟨group, member, inGroup⟩)⟩

/-- Group-row rule: for every context, query and group with a row, the row from which the group's
expressions read ({name}`Query.groupRow`) is one of the group's rows: the first row, or for a
{lit}`min` or {lit}`max` call that decides the row, the first row with the call's value, or the
last row when every operand is NULL. Proof sketch: by cases on the deciding call; a found row is a
member, and the first and the last row of a nonempty list are members. -/
theorem Query.groupRow_mem (context : EvalContext) (query : Query) {group : List (List Value)}
    (nonempty : group ≠ []) : query.groupRow context group ∈ group := by
  have first : group.headD [] ∈ group := by
    cases group with
    | nil => exact absurd rfl nonempty
    | cons head tail => exact List.mem_cons_self ..
  unfold Query.groupRow
  split
  · rename_i call _
    unfold Aggregate.decidingRow
    split
    all_goals first
      | exact first
      | (dsimp only
         split
         · cases group with
           | nil => exact absurd rfl nonempty
           | cons head tail =>
             rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil head tail)]
             exact List.getLast_mem _
         · cases found : group.find? _ with
           | none => exact first
           | some row => exact List.mem_of_find?_eq_some found)
  · exact first

/-! The rules of the {lit}`aggregate` and {lit}`having` phases of a query (ADR 0027, D1): the
records of an aggregate query ({name}`Belay.Sqlite.Model.Resolved.records`) are the records of its
groups ({lit}`Query.groupRecord`) that {lit}`HAVING` keeps ({lit}`Query.keepsGroup`), in the order of the groups. So an aggregate
query without {lit}`GROUP BY` and {lit}`HAVING` has exactly one record, also over no row, and a
grouped query over no row has none. {lit}`HAVING` reads the row of the group
({name}`Belay.Sqlite.Model.Resolved.Query.groupRow`), which is the model's row: where SQLite's plan
decides the row of a group, native SQLite can read another row. -/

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

/-! The rules of an aggregate query without {lit}`GROUP BY` (ADR 0027, D1): its one group is the
rows that {lit}`WHERE` keeps, so it has one result row, also when no row is kept, and it fails exactly
when an aggregate fails over the kept rows. {lit}`SELECT sum(c) FROM t WHERE p` is such a query. -/

/-- Ungrouped overflow rule: for every context, rows and query with aggregates
({lit}`query.aggregate = true`), without {lit}`GROUP BY` and with a {lit}`LIMIT` other than 0, the
query fails ({name}`Query.fails`) exactly when an aggregate fails ({name}`Aggregate.fails`) over the rows
that {lit}`WHERE` keeps: a hidden aggregate of the query or an aggregate result column. For example, the
query {lit}`SELECT sum(c) FROM t` fails exactly when the sum of the column overflows. Proof sketch: the
one group is the kept rows ({name}`queryGroups_ungrouped`). -/
theorem Query.fails_ungrouped (context : EvalContext) {query : Query} (aggregate : query.aggregate = true)
    (ungrouped : query.groupBy = []) (limit : query.limit ≠ some 0) (rows : List (List Value)) :
    query.fails context rows =
      (query.aggregates.any (·.fails context (filtered context query rows)) || query.columns.any fun
        | .aggregate aggregate => aggregate.fails context (filtered context query rows)
        | .scalar _ => false) := by
  have someLimit : (query.limit != some 0) = true := by simpa using limit
  simp only [Query.fails, aggregate, someLimit, queryGroups_ungrouped context ungrouped, Bool.true_and,
    List.any_cons, List.any_nil, Bool.or_false, BlockCertificate.group_default,
    GroupCertificate.call_default, GroupCertificate.columnCall_default]
  conv => rhs; rw [← List.zipIdx_map_fst 0 query.columns, List.any_map]
  congr 2
  funext ⟨column, _⟩
  cases column <;> rfl

/-- Ungrouped result rule: for every context, rows and query with aggregates, that is no compound
and has no {lit}`DISTINCT`, {lit}`GROUP BY`, {lit}`HAVING`, {lit}`ORDER BY`, {lit}`OFFSET` or
{lit}`LIMIT`, the possible results are one result of one group of one row: the row of the group
of the rows that {lit}`WHERE` keeps ({name}`Query.groupRecord`). This also holds when no row is
kept: for example, {lit}`SELECT count(*) FROM t WHERE false` has the one row {lit}`0`. Proof
sketch: the result law of a query without order or window
({name}`Query.possibleResults_unordered`) with the one record of the ungrouped rule
({name}`records_ungrouped`); the canonical form of one row is the group of the row. -/
theorem Query.possibleResults_ungrouped (context : EvalContext) {query : Query} (single : query.compound = none)
    (noDistinct : query.distinct = none) (aggregate : query.aggregate = true) (ungrouped : query.groupBy = [])
    (noHaving : query.having = none) (unordered : query.orderBy = []) (noOffset : query.offset = 0)
    (noLimit : query.limit = none) (rows : List (List Value)) :
    query.possibleResults context rows =
      [[Bags.Bag.ofList [(query.groupRecord context (filtered context query rows)).1]]] := by
  rw [Query.possibleResults_unordered context unordered noOffset noLimit,
    Query.results_unordered context single noDistinct unordered noOffset noLimit,
    records_ungrouped context aggregate ungrouped noHaving]
  simp [Bags.Ranked.canon_cons_ofList, Bags.Ranked.canon_nil, Bags.Ranked.allEqual_iff]

/-- Ungrouped membership rule: for every context, query with the premises of
{name}`Query.possibleResults_ungrouped`, rows and result that the model permits for the query over the
rows, the result is one group of one row, the row of the group of the rows that {lit}`WHERE` keeps
({name}`Query.groupRecord`). Proof sketch: {name}`Query.possibleResults_ungrouped` has one element. -/
theorem Query.mem_possibleResults_ungrouped (context : EvalContext) {query : Query} (single : query.compound = none)
    (noDistinct : query.distinct = none) (aggregate : query.aggregate = true) (ungrouped : query.groupBy = [])
    (noHaving : query.having = none) (unordered : query.orderBy = []) (noOffset : query.offset = 0)
    (noLimit : query.limit = none) {rows : List (List Value)} {result : Bags.Ranked (List Value)}
    (member : result ∈ query.possibleResults context rows) :
    result = [Bags.Bag.ofList [(query.groupRecord context (filtered context query rows)).1]] := by
  rw [Query.possibleResults_ungrouped context single noDistinct aggregate ungrouped noHaving unordered noOffset
    noLimit] at member
  simpa using member

/-- Ungrouped list rule: for every context, query with the premises of
{name}`Query.possibleResults_ungrouped`, rows, result that the model permits for the query over the
rows and list {lit}`L` that the result permits ({name}`Bags.Ranked.arrange`), {lit}`L` is the one
row of the group of the rows that {lit}`WHERE` keeps ({name}`Query.groupRecord`). Proof sketch:
the result is one group of one row ({name}`Query.mem_possibleResults_ungrouped`), which permits
only the list of the row. -/
theorem Query.arrange_possibleResults_ungrouped (context : EvalContext) {query : Query} (single : query.compound = none)
    (noDistinct : query.distinct = none) (aggregate : query.aggregate = true) (ungrouped : query.groupBy = [])
    (noHaving : query.having = none) (unordered : query.orderBy = []) (noOffset : query.offset = 0)
    (noLimit : query.limit = none) {rows : List (List Value)} {result : Bags.Ranked (List Value)}
    {L : List (List Value)} (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    L = [(query.groupRecord context (filtered context query rows)).1] := by
  rw [Query.mem_possibleResults_ungrouped context single noDistinct aggregate ungrouped noHaving unordered noOffset
    noLimit member, Bags.Ranked.arrange_singleton, Bags.Bag.arrange_apply, Bags.Bag.ofList_eq_iff] at arranged
  exact List.perm_singleton.mp arranged

end Belay.Sqlite.Model.Resolved
