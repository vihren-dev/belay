module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Bags.ChoiceLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws

public section

set_option doc.verso true

/-! The rules of the result phase of a SELECT (ADR 0027 D1): every list of rows that a result
that the model permits gives ({name}`Belay.Sqlite.Model.Resolved.Query.possibleResults`,
{name}`Belay.Sqlite.Model.Bags.Ranked.arrange`) is a permutation of a sublist of the rows of the
query's records ({name}`Belay.Sqlite.Model.Resolved.Query.uniqueRecords`), whatever the
{lit}`ORDER BY` terms and the window. So each row of the list is a row of a record, a row occurs
in the list at most as often as in the records, and the list has at most as many rows. Without
{lit}`OFFSET` and {lit}`LIMIT`, each list is a permutation of all the rows of the records. The
alternatives are those that the model represents: where SQLite's plan chooses the row of a group,
the model gives one row ({lit}`Query.groupRow`, ADR 0027 D4), so the rules do not cover the
results of the other rows. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- For every window and list, the rows that the window takes ({name}`Bags.slice`) are a sublist
of the list. Proof sketch: a drop and a take of a drop are sublists. -/
theorem slice_sublist {α : Type} (skip : Nat) (keep : Option Nat) (items : List α) :
    (Bags.slice skip keep items).Sublist items := by
  cases keep with
  | none => rw [Bags.slice_none]; exact List.drop_sublist _ _
  | some keep => rw [Bags.slice_some]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- Result rule: for every context, query, rows, result that the model permits
({name}`Query.possibleResults`) and list {lit}`L` that the result permits
({name}`Bags.Ranked.arrange`), some sublist of the rows of the query's records
({name}`Query.uniqueRecords`) has {lit}`L` as a permutation. This holds for every
{lit}`ORDER BY`, {lit}`OFFSET` and {lit}`LIMIT`. Proof sketch: {lit}`L` is the window over a
permutation of the records ({name}`Query.exists_sorted_of_arrange`), a sublist of it
({name}`slice_sublist`); a sublist of a permutation is a permutation of a sublist. -/
theorem Query.exists_sublist_of_mem_possibleResults {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    ∃ picked, picked.Sublist ((query.uniqueRecords context rows).map Prod.fst) ∧ L.Perm picked := by
  obtain ⟨sorted, perm, -, rfl⟩ := Query.exists_sorted_of_arrange member arranged
  obtain ⟨other, otherPerm, otherSublist⟩ :=
    List.exists_perm_sublist ((slice_sublist query.offset query.limit sorted).map Prod.fst) (perm.map Prod.fst)
  exact ⟨other, otherSublist, otherPerm.symm⟩

/-- For every context, query, rows, result that the model permits and row of the bag of the rows of
the result ({name}`Bags.Ranked.toBag`), the row is the row of a record of the query
({name}`Query.uniqueRecords`). Proof sketch: the row is in a list that the result permits
({name}`Bags.Ranked.exists_arrange_of_mem_toBag`); a permutation keeps the members, and a sublist has
only members of its list ({name}`Query.exists_sublist_of_mem_possibleResults`). -/
theorem Query.mem_of_mem_possibleResults {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} (member : result ∈ query.possibleResults context rows) {row : List Value}
    (inResult : row ∈ result.toBag) : row ∈ (query.uniqueRecords context rows).map Prod.fst := by
  obtain ⟨L, arranged, inList⟩ := Bags.Ranked.exists_arrange_of_mem_toBag inResult
  obtain ⟨picked, sublist, perm⟩ := Query.exists_sublist_of_mem_possibleResults member arranged
  exact sublist.subset (perm.mem_iff.mp inList)

/-- For every context, query, rows, result that the model permits and list that the result
permits, the list has at most as many rows as the query has records ({name}`Query.uniqueRecords`).
Proof sketch: a permutation keeps the length, and a sublist is at most as long as its list. -/
theorem Query.length_le_of_mem_possibleResults {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} {L : List (List Value)} (member : result ∈ query.possibleResults context rows)
    (arranged : result.arrange L) : L.length ≤ (query.uniqueRecords context rows).length := by
  obtain ⟨picked, sublist, perm⟩ := Query.exists_sublist_of_mem_possibleResults member arranged
  simpa [perm.length_eq] using sublist.length_le

/-- Result rule without a window: for every context, query with {lit}`OFFSET` 0 and no
{lit}`LIMIT`, rows, result that the model permits and list that the result permits, the list is
a permutation of the rows of all the query's records ({name}`Query.uniqueRecords`). This holds
for every {lit}`ORDER BY`. Proof sketch: without a window, the list is the rows of a permutation
of the records ({name}`Query.exists_sorted_of_arrange`). -/
theorem Query.perm_of_mem_possibleResults {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} {L : List (List Value)} (offset : query.offset = 0)
    (limit : query.limit = none) (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    L.Perm ((query.uniqueRecords context rows).map Prod.fst) := by
  obtain ⟨sorted, perm, -, rfl⟩ := Query.exists_sorted_of_arrange member arranged
  simpa [offset, limit, Bags.slice_none] using perm.map Prod.fst

/-! The rules of the filter and projection phases of a SELECT (ADR 0027 D1): {lit}`WHERE` keeps a
sublist of the source rows, and a query without aggregation, {lit}`DISTINCT` or a compound gives
one result row for each row that {lit}`WHERE` keeps ({lit}`Query.rowOutput`).
Each permitted output is a permutation of the projected rows from a sublist of the kept
rows. Without a window, the output includes all the projected rows. The existence and
emptiness rules below follow from this result. -/

/-- The result row of a query without aggregation for one source row: each scalar column's value
on the row, and each aggregate column over the list of that one row, as {name}`records` gives
them. -/
def Query.rowOutput (context : EvalContext) (query : Query) (row : List Value) : List Value :=
  query.columns.map fun
    | .scalar expression => expression.eval context row
    | .aggregate aggregate => aggregate.eval context [row]

/-- For every context and query, the result row function of the query
({name}`Query.rowOutput`) is the value of each column on the row. Proof sketch: the right side is the
definition of {name}`Query.rowOutput`. -/
theorem Query.rowOutput_eq (context : EvalContext) (query : Query) :
    query.rowOutput context = fun row => query.columns.map fun
      | .scalar expression => expression.eval context row
      | .aggregate aggregate => aggregate.eval context [row] := by rfl

/-- Filter rule: for every context, query and rows, the rows that {lit}`WHERE` keeps
({name}`filtered`) are a sublist of the rows. -/
theorem filtered_sublist (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (filtered context query rows).Sublist rows := List.filter_sublist

/-- Filter rule: for every context, query without {lit}`WHERE` and rows, {lit}`WHERE` keeps all
the rows ({name}`filtered`). -/
theorem filtered_of_filter_none (context : EvalContext) {query : Query} (noFilter : query.filter = none)
    (rows : List (List Value)) : filtered context query rows = rows := by
  simp [filtered, noFilter]

/-- Projection rule: for every context, query without aggregation and rows, the rows of the
query's records ({name}`records`) are the result rows of the rows, in order
({name}`Query.rowOutput`). Proof sketch: without aggregation, {name}`records` maps each row to
its result row and its sort values. -/
theorem records_outputs_plain (context : EvalContext) {query : Query} (plain : query.aggregate = false)
    (rows : List (List Value)) :
    (records context query rows).map Prod.fst = rows.map (query.rowOutput context) := by
  simp [records, plain, Query.rowOutput, Function.comp_def]
  intro _ _ _ _
  rfl

/-- Plain records rule: for every context, query without aggregation and rows, the records of the
query ({name}`records`) are, for each row in order, its output (the value of each scalar column on
the row, and of each aggregate column over the list of that one row) and its sort values (the value of
each {lit}`ORDER BY` expression on the row, or the output column that the term names). Proof sketch:
the branch of {name}`records` without aggregation. -/
theorem records_plain (context : EvalContext) {query : Query} (plain : query.aggregate = false)
    (rows : List (List Value)) :
    records context query rows = rows.map fun row =>
      let output := query.columns.map fun
        | .scalar expression => expression.eval context row
        | .aggregate aggregate => aggregate.eval context [row]
      (output, query.orderBy.map fun term => match term.key with
        | .expression expression => expression.eval context row
        | .output index => output.getD index .null) := by
  simp only [records, plain]
  rfl

/-- Projection rule: for every context, query that is no compound and has no {lit}`DISTINCT` and
no aggregation, and rows, the rows of the query's records ({name}`Query.uniqueRecords`) are the
result rows ({name}`Query.rowOutput`) of the rows that {lit}`WHERE` keeps ({name}`filtered`), in
order. Proof sketch: without a compound or {lit}`DISTINCT`, the records are {name}`records` of the
kept rows ({name}`records_outputs_plain`). -/
theorem Query.uniqueRecords_outputs_plain (context : EvalContext) {query : Query} (single : query.compound = none)
    (noDistinct : query.distinct = none) (plain : query.aggregate = false) (rows : List (List Value)) :
    (query.uniqueRecords context rows).map Prod.fst = (filtered context query rows).map (query.rowOutput context) := by
  simp only [Query.uniqueRecords, single, noDistinct]
  exact records_outputs_plain context plain _

/-- Plain row rule: for every context, query that is no compound and has no {lit}`DISTINCT` and no
aggregation, rows, result that the model permits and row of the bag of the rows of the result
({name}`Bags.Ranked.toBag`), some source row is in the rows, the {lit}`WHERE` condition, if any, is
true for it, and the row is its result row ({name}`Query.rowOutput`). Proof sketch: the row is the
row of a record ({name}`Query.mem_of_mem_possibleResults`), which is the result row of a kept row
({name}`Query.uniqueRecords_outputs_plain`, {name}`mem_filtered`). -/
theorem Query.mem_possibleResults_plain {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)}
    (single : query.compound = none) (noDistinct : query.distinct = none) (plain : query.aggregate = false)
    (member : result ∈ query.possibleResults context rows) {row : List Value} (inResult : row ∈ result.toBag) :
    ∃ source ∈ rows, query.filter.all (fun condition => truthy (condition.eval context source)) = true ∧
      row = query.rowOutput context source := by
  have found := Query.mem_of_mem_possibleResults member inResult
  rw [Query.uniqueRecords_outputs_plain context single noDistinct plain] at found
  obtain ⟨source, kept, rfl⟩ := List.mem_map.mp found
  exact ⟨source, ((mem_filtered context query rows source).mp kept).1,
    ((mem_filtered context query rows source).mp kept).2, rfl⟩

/-- Plain cardinality rule: for every context, query that is no compound and has no
{lit}`DISTINCT`, aggregation, {lit}`OFFSET` or {lit}`LIMIT`, rows, result that the model permits
and list that the result permits, the list is a permutation of the result rows
({name}`Query.rowOutput`) of all the rows that {lit}`WHERE` keeps ({name}`filtered`): it has as
many rows, and each row as often. Proof sketch: {name}`Query.perm_of_mem_possibleResults` with
{name}`Query.uniqueRecords_outputs_plain`. -/
theorem Query.perm_of_mem_possibleResults_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (single : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (offset : query.offset = 0) (limit : query.limit = none)
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    L.Perm ((filtered context query rows).map (query.rowOutput context)) :=
  Query.uniqueRecords_outputs_plain context single noDistinct plain rows ▸
    Query.perm_of_mem_possibleResults offset limit member arranged

/-- For every context, query that is no compound and has no {lit}`DISTINCT`, aggregation,
{lit}`OFFSET` or {lit}`LIMIT`, rows and result that the model permits: the bag of all the rows of
the result ({name}`Bags.Ranked.toBag`) has as many rows as {lit}`WHERE` keeps ({name}`filtered`).
Proof sketch: the result permits a list ({name}`Bags.Ranked.arrange_nonempty`) with the rows of
the bag ({name}`Bags.Ranked.mem_toBag_of_arrange`), which is a permutation of the result rows of
the kept rows ({name}`Query.perm_of_mem_possibleResults_plain`). -/
theorem Query.card_toBag_of_mem_possibleResults_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)}
    (single : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (offset : query.offset = 0) (limit : query.limit = none)
    (member : result ∈ query.possibleResults context rows) :
    result.toBag.card = (filtered context query rows).length := by
  obtain ⟨L, arranged⟩ := Bags.Ranked.arrange_nonempty result
  rw [(Bags.Ranked.mem_toBag_of_arrange arranged []).2,
    (Query.perm_of_mem_possibleResults_plain single noDistinct plain offset limit member arranged).length_eq,
    List.length_map]

/-- Filtering tests the optional predicate against each row.
Proof sketch: expand the filter operation. -/
theorem filtered_eq (context : EvalContext) (query : Query) (rows : List (List Value)) :
    filtered context query rows =
      rows.filter fun row => query.filter.all fun condition => truthy (condition.eval context row) := by rfl

/-! The existence and emptiness rules of a SELECT without a window (ADR 0027 D1): for a query
without aggregation, {lit}`DISTINCT`, a compound or a window, each result that the model permits
has a row exactly when {lit}`WHERE` keeps a row, and has no row exactly when {lit}`WHERE` keeps
none. These rules follow from the projection rules above. -/

/-- Plain existence rule: for every context, query that is no compound and has no {lit}`DISTINCT`,
aggregation, {lit}`OFFSET` or {lit}`LIMIT`, and rows, each result that the model permits has a row
(the bag of its rows, {name}`Bags.Ranked.toBag`, is not empty) exactly when {lit}`WHERE` keeps
some row: a row of the rows for which the condition, if any, is true. Proof sketch: each result
has as many rows as {lit}`WHERE` keeps ({name}`Query.card_toBag_of_mem_possibleResults_plain`),
and the model permits some result ({name}`Query.possibleResults_ne_nil`). -/
theorem Query.forall_possibleResults_ne_nil_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} (single : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (offset : query.offset = 0) (limit : query.limit = none) :
    (∀ result ∈ query.possibleResults context rows, result.toBag.card ≠ 0) ↔
      ∃ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = true := by
  have kept (result : Bags.Ranked (List Value)) (member : result ∈ query.possibleResults context rows) :
      result.toBag.card ≠ 0 ↔ filtered context query rows ≠ [] := by
    rw [Query.card_toBag_of_mem_possibleResults_plain single noDistinct plain offset limit member, Ne,
      List.length_eq_zero_iff]
  have someKept : filtered context query rows ≠ [] ↔
      ∃ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = true := by
    constructor
    · intro nonempty
      obtain ⟨row, member⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨row, (mem_filtered context query rows row).mp member⟩
    · rintro ⟨row, inRows, holds⟩
      exact List.ne_nil_of_mem ((mem_filtered context query rows row).mpr ⟨inRows, holds⟩)
  rw [← someKept]
  constructor
  · intro every
    obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil _ (Query.possibleResults_ne_nil context query rows)
    exact (kept result member).mp (every result member)
  · exact fun some result member => (kept result member).mpr some

/-- Plain emptiness rule: for every context, query that is no compound and has no {lit}`DISTINCT`,
aggregation, {lit}`OFFSET` or {lit}`LIMIT`, and rows, each result that the model permits has no row
(the bag of its rows, {name}`Bags.Ranked.toBag`, is empty) exactly when {lit}`WHERE` keeps no row:
for each row of the rows, the condition is present and not true. Proof sketch: each result has as
many rows as {lit}`WHERE` keeps ({name}`Query.card_toBag_of_mem_possibleResults_plain`), and the
model permits some result ({name}`Query.possibleResults_ne_nil`). -/
theorem Query.forall_possibleResults_eq_nil_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} (single : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (offset : query.offset = 0) (limit : query.limit = none) :
    (∀ result ∈ query.possibleResults context rows, result.toBag.card = 0) ↔
      ∀ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = false := by
  have kept (result : Bags.Ranked (List Value)) (member : result ∈ query.possibleResults context rows) :
      result.toBag.card = 0 ↔ filtered context query rows = [] := by
    rw [Query.card_toBag_of_mem_possibleResults_plain single noDistinct plain offset limit member,
      List.length_eq_zero_iff]
  have noneKept : filtered context query rows = [] ↔
      ∀ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = false := by
    rw [List.eq_nil_iff_forall_not_mem]
    exact ⟨fun absent row inRows => by
        simpa [mem_filtered, inRows] using absent row,
      fun every row member => by
        have := (mem_filtered context query rows row).mp member
        simp [every row this.1] at this⟩
  rw [← noneKept]
  constructor
  · intro every
    obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil _ (Query.possibleResults_ne_nil context query rows)
    exact (kept result member).mp (every result member)
  · exact fun none result member => (kept result member).mpr none

/-! The rules of the {lit}`order` and {lit}`window` phases of a query (ADR 0027, D1): every result
that the model permits ({name}`Belay.Sqlite.Model.Resolved.Query.possibleResults`) is the rows of
records in the order of the {lit}`ORDER BY` terms, which compare their sort values, not their
result rows: a sort key need not be a result column. The records are a permutation of a sublist
of the query's records. Records that the terms do not separate can come in any order, and a window
that cuts their tie group can take any of them, so tied rows need not be the same. Each rule reads
a list of rows that a result permits ({name}`Belay.Sqlite.Model.Bags.Ranked.arrange`). The rules that
depend on the window ({lit}`OFFSET` and {lit}`LIMIT`) are in the module
{lit}`Belay.Sqlite.Model.SelectWindowOrderRules`. -/

/-- Permutation-lift rule: for every function, list and permutation of the list's images, some
permutation of the list has the permutation as its images. Proof sketch: induction on the
permutation's items; the first item is the image of some item of the list, which moves to the
front. -/
theorem exists_perm_map_eq {α β : Type} (f : α → β) :
    ∀ {images : List β} {items : List α}, images.Perm (items.map f) → ∃ moved : List α, moved.Perm items ∧ moved.map f = images
  | [], items, perm => ⟨[], by simp_all, rfl⟩
  | image :: rest, items, perm => by
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp (perm.subset (List.mem_cons_self ..))
    obtain ⟨before, after, rfl⟩ := List.append_of_mem member
    have restPerm : rest.Perm ((before ++ after).map f) :=
      (perm.trans (by simp)).cons_inv
    obtain ⟨moved, movedPerm, images⟩ := exists_perm_map_eq f restPerm
    exact ⟨item :: moved, ((movedPerm.cons item).trans List.perm_middle.symm), by simp [images]⟩

/-- Order rule: for every context, query, rows, result that the model permits
({name}`Query.possibleResults`) and list {lit}`L` that the result permits
({name}`Bags.Ranked.arrange`), {lit}`L` is the rows of some records that:
- are a permutation of a sublist of the query's records ({name}`Query.uniqueRecords`);
- are in order by the {lit}`ORDER BY` terms: each record's sort values compare as at most every
  later record's ({name}`compareSort`).

This holds for every {lit}`OFFSET` and {lit}`LIMIT`. Without {lit}`ORDER BY` every two records are in
order, so the rule then says only the first point. Proof sketch: {lit}`L` is the window over a
permutation of the records in order ({name}`Query.exists_sorted_of_arrange`); the window is a
sublist of it ({name}`slice_sublist`), which keeps the order. -/
theorem Query.exists_sorted_of_mem_possibleResults {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    ∃ ordered : List Record,
      (∃ picked : List Record, picked.Sublist (query.uniqueRecords context rows) ∧ ordered.Perm picked) ∧
        ordered.Pairwise (fun a b =>
          (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) a.2 b.2).isLE) ∧
        L = ordered.map Prod.fst := by
  obtain ⟨sorted, perm, pairwise, rfl⟩ := Query.exists_sorted_of_arrange member arranged
  obtain ⟨other, otherPerm, otherSublist⟩ :=
    List.exists_perm_sublist (slice_sublist query.offset query.limit sorted) perm
  exact ⟨_, ⟨other, otherSublist, otherPerm.symm⟩, pairwise.sublist (slice_sublist _ _ _), rfl⟩

/-! The rules of the {lit}`order` and {lit}`window` phases of a query that depend on its window
({lit}`OFFSET` and {lit}`LIMIT`): without a window, a result is all the query's records in order; with
a window, the result has the length that the window takes; and the order rule in a form that applies
only to a query with a window, so that a procedure that applies every matching rule does not also give
the weaker fact for a query without one. -/

/-- Order rule without a window: for every context, query with {lit}`OFFSET` 0 and no
{lit}`LIMIT`, rows, result that the model permits and list {lit}`L` that the result permits,
{lit}`L` is the rows of a permutation of all the query's records ({name}`Query.uniqueRecords`) in
order by the {lit}`ORDER BY` terms ({name}`compareSort`). Proof sketch: without a window,
{lit}`L` is the rows of a sorted permutation of the records
({name}`Query.exists_sorted_of_arrange`). -/
theorem Query.exists_sorted_perm_of_mem_possibleResults {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (offset : query.offset = 0) (limit : query.limit = none)
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    ∃ ordered : List Record, ordered.Perm (query.uniqueRecords context rows) ∧
      ordered.Pairwise (fun a b =>
        (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) a.2 b.2).isLE) ∧
      L = ordered.map Prod.fst := by
  obtain ⟨sorted, perm, pairwise, rfl⟩ := Query.exists_sorted_of_arrange member arranged
  exact ⟨sorted, perm, pairwise, by simp [offset, limit, Bags.slice_none]⟩

/-- Window rule: for every context, query, rows, result that the model permits and list
{lit}`L` that the result permits, {lit}`L` has as many rows as the window takes of the query's
records ({name}`Query.uniqueRecords`):
- without {lit}`LIMIT`, the number of records after {lit}`OFFSET`, 0 when the offset is past the end;
- with {lit}`LIMIT` {lit}`limit`, the smaller of {lit}`limit` and that number.

Proof sketch: {lit}`L` is the window over a permutation of the records
({name}`Query.exists_sorted_of_arrange`), so count the rows after dropping the offset and taking the limit. -/
theorem Query.length_of_mem_possibleResults {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    (query.limit = none → L.length = (query.uniqueRecords context rows).length - query.offset) ∧
      ∀ limit, query.limit = some limit →
        L.length = min limit ((query.uniqueRecords context rows).length - query.offset) := by
  obtain ⟨sorted, perm, -, rfl⟩ := Query.exists_sorted_of_arrange member arranged
  rw [List.length_map]
  refine ⟨fun none => ?_, fun limit some => ?_⟩
  · simp [none, Bags.slice_none, perm.length_eq]
  · simp [some, Bags.slice_some, perm.length_eq]

/-- Window order rule: for every context, query with an {lit}`OFFSET` other than 0 or a {lit}`LIMIT`,
rows, result that the model permits for the query over the rows and list {lit}`L` that the result
permits, {lit}`L` is the rows of a permutation of a sublist of the records in order by the
{lit}`ORDER BY` terms, as {name}`Query.exists_sorted_of_mem_possibleResults` says. The premise on
the window only routes the rule: without a window,
{name}`Query.exists_sorted_perm_of_mem_possibleResults` gives all the records, which is more.
Proof sketch: {name}`Query.exists_sorted_of_mem_possibleResults`, which does not use the premise. -/
theorem Query.exists_sorted_of_mem_possibleResults_window {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (_window : query.offset ≠ 0 ∨ query.limit ≠ none)
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    ∃ ordered : List Record,
      (∃ picked : List Record, picked.Sublist (query.uniqueRecords context rows) ∧ ordered.Perm picked) ∧
        ordered.Pairwise (fun a b =>
          (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) a.2 b.2).isLE) ∧
        L = ordered.map Prod.fst :=
  Query.exists_sorted_of_mem_possibleResults member arranged

/-! Running a single query block after binding its window. -/

/-- Run rule: for every context, query that is no compound, rows and query {lit}`bound` that the
window binds to with the values of the context ({name}`Query.bindWindow`), the run of the query
({name}`Query.run`) is: the result rows of {lit}`bound`; the fault {lean}`Fault.must` when
{lit}`bound` certainly fails ({name}`Query.mustFail`), else {lean}`Fault.may` when it possibly
fails ({name}`Query.mayFail`), else {lean}`Fault.none`; the overflow of {name}`Query.fails`; and
no mismatch. Proof sketch: the definition of {name}`Query.run`. -/
theorem Query.run_single (context : EvalContext) (query : Query) (rows : List (List Value)) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound) :
    query.run context rows =
      { rows := bound.results context rows,
        fault := if bound.mustFail context rows then .must
          else if bound.mayFail context rows then .may else .none,
        overflow := bound.fails context rows, mismatch := false } := by
  simp [Query.run, single, window]

/-- For every context, query that is no compound, rows and query {lit}`bound` that the window
binds to: the run has no mismatch, no overflow and no fault exactly when {lit}`bound` has no
failing aggregate ({name}`Query.fails`), does not certainly fail ({name}`Query.mustFail`),
and does not possibly fail ({name}`Query.mayFail`). A {lit}`DISTINCT` whose kept records depend
on the plan gives no fault. Proof sketch: {name}`Query.run_single` and a case split on the two
Booleans of the fault. -/
theorem Query.run_clean_iff (context : EvalContext) (query : Query) (rows : List (List Value)) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound) :
    ((query.run context rows).mismatch = false ∧ (query.run context rows).overflow = false ∧
        (query.run context rows).fault = .none) ↔
      bound.fails context rows = false ∧ bound.mustFail context rows = false ∧
        bound.mayFail context rows = false := by
  rw [Query.run_single context query rows single window]
  cases bound.mustFail context rows <;> cases bound.mayFail context rows <;> simp

end Resolved

/-- An invalid window gives a mismatch before any rows are produced.
Proof sketch: the single-query branch returns the mismatch record. -/
theorem Resolved.Query.run_invalid_window (context : Resolved.EvalContext) (query : Resolved.Query)
    (rows : List (List Value)) (single : query.compound = none) (window : query.bindWindow context.parameters = none) :
    query.run context rows = { rows := [], fault := .none, overflow := false, mismatch := true } := by
  simp [Resolved.Query.run, single, window]

end Belay.Sqlite.Model
