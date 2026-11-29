import Belay.Sqlite.Model.Queries.Evaluation.SelectWindowRules

set_option doc.verso true

/-! The rules of the filter and projection phases of a SELECT (ADR 0027 D1): {lit}`WHERE` keeps a
sublist of the source rows, and a query without aggregation, {lit}`DISTINCT` or a compound gives
one result row for each row that {lit}`WHERE` keeps ({lit}`Query.rowOutput`).
With the result rules ({lit}`SelectWindowRules.lean`), every list of rows that a result that the
model permits for such a query permits is a permutation of the result rows of a sublist of the kept
rows, and of all of them without a window. The existence and emptiness rules that follow from
these are in {lit}`SelectExistenceRules.lean`. -/

namespace Belay.Sqlite.Model.Resolved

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
      | .aggregate aggregate => aggregate.eval context [row] := rfl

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

/-- Plain result rule: for every context, query that is no compound and has no {lit}`DISTINCT` and
no aggregation, rows, result that the model permits ({name}`Query.possibleResults`) and list
{lit}`L` that the result permits ({name}`Bags.Ranked.arrange`), some sublist of the rows that
{lit}`WHERE` keeps ({name}`filtered`) has result rows ({name}`Query.rowOutput`) of which {lit}`L`
is a permutation. This holds for every {lit}`ORDER BY`, {lit}`OFFSET` and {lit}`LIMIT`. Proof
sketch: {name}`Query.exists_sublist_of_mem_possibleResults` with
{name}`Query.uniqueRecords_outputs_plain`; a sublist of the mapped rows is the map of a sublist. -/
theorem Query.exists_rows_of_mem_possibleResults_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (single : query.compound = none) (noDistinct : query.distinct = none) (plain : query.aggregate = false)
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    ∃ picked : List (List Value), picked.Sublist (filtered context query rows) ∧ L.Perm (picked.map (query.rowOutput context)) := by
  obtain ⟨outputs, sublist, perm⟩ := Query.exists_sublist_of_mem_possibleResults member arranged
  rw [Query.uniqueRecords_outputs_plain context single noDistinct plain] at sublist
  obtain ⟨picked, pickedSublist, rfl⟩ := List.sublist_map_iff.mp sublist
  exact ⟨picked, pickedSublist, perm⟩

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

end Belay.Sqlite.Model.Resolved
