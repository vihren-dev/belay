module

public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SourceLaws
import all Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws

public section

set_option doc.verso true

/-! Matched and unmatched rows of joins. -/

namespace Belay.Sqlite.Model.Resolved

/-- The rows of a join for one left row as a filter: the left row followed by each candidate for
which the {lit}`ON` condition is true, in candidate order. -/
def matchedRows (context : EvalContext) (join : QuerySource) (candidates : List (List Value)) (row : List Value) :
    List (List Value) :=
  (candidates.filter fun cells => join.matches context (row ++ cells)).map (row ++ ·)

/-- Match rule: for every context, left row, join and candidate rows, {name}`joinMatches` gives
exactly {name}`matchedRows`: each matching candidate once for each time it occurs, in candidate
order. Proof sketch: induction on the candidates. -/
theorem joinMatches_eq (context : EvalContext) (row : List Value) (join : QuerySource) :
    ∀ candidates : List (List Value), joinMatches context row join candidates = matchedRows context join candidates row
  | [] => rfl
  | cells :: rest => by
    have later := joinMatches_eq context row join rest
    unfold matchedRows at later ⊢
    unfold joinMatches at later ⊢
    by_cases matched : join.matches context (row ++ cells) = true <;> simp_all

/-- The rows of a left join for one left row: its {name}`matchedRows`, or, without a match, the
left row followed by one NULL for each of the {lit}`columns` columns of the source. -/
def paddedRows (context : EvalContext) (join : QuerySource) (columns : Nat) (candidates : List (List Value))
    (row : List Value) : List (List Value) :=
  if (matchedRows context join candidates row).isEmpty then [row ++ List.replicate columns .null]
  else matchedRows context join candidates row

/-- For every context, inner or right join, source width and candidate rows, the rows of
{name}`joinRow` for a left row are its {name}`matchedRows`. Proof sketch: such a join gives
{name}`joinMatches`, which {name}`joinMatches_eq` rewrites. -/
theorem joinRow_matched (context : EvalContext) {join : QuerySource} (kind : join.kind = .inner ∨ join.kind = .right)
    (columns : Nat) (candidates : List (List Value)) :
    joinRow context join columns candidates = matchedRows context join candidates := by
  funext row
  rcases kind with kind | kind <;> simp [joinRow, kind, joinMatches_eq]

/-- For every context, left or full join, source width and candidate rows, the rows of
{name}`joinRow` for a left row are its {name}`paddedRows`. Proof sketch: both test whether the
matches are empty; {name}`joinMatches_eq` rewrites the matches. -/
theorem joinRow_padded (context : EvalContext) {join : QuerySource} (kind : join.kind = .left ∨ join.kind = .full)
    (columns : Nat) (candidates : List (List Value)) :
    joinRow context join columns candidates = paddedRows context join columns candidates := by
  funext row
  rcases kind with kind | kind <;> simp [joinRow, kind, joinMatches_eq, paddedRows]

/-- Inner join rule: for every context, inner join, left width, left rows, source width, candidate
rows and enclosing cells, the joined rows are the {name}`matchedRows` of each left row, in left
order. Proof sketch: an inner join adds no unmatched row, and {name}`joinRow_matched` gives the rows
of each left row. -/
theorem joinRows_inner (context : EvalContext) {join : QuerySource} (inner : join.kind = .inner) (width : Nat)
    (left : List (List Value)) (columns : Nat) (candidates : List (List Value)) (outer : List Value) :
    joinRows context width left join columns candidates outer = left.flatMap (matchedRows context join candidates) := by
  simp [joinRows, inner, joinRow_matched context (.inl inner)]

/-- Left join rule: for every context, left join, left width, left rows, source width, candidate
rows and enclosing cells, the joined rows are the {name}`paddedRows` of each left row, in left
order: each left row is kept, with NULL source cells when no candidate matches it. Proof sketch: a
left join adds no unmatched row, and {name}`joinRow_padded` gives the rows of each left row. -/
theorem joinRows_left (context : EvalContext) {join : QuerySource} (kind : join.kind = .left) (width : Nat)
    (left : List (List Value)) (columns : Nat) (candidates : List (List Value)) (outer : List Value) :
    joinRows context width left join columns candidates outer = left.flatMap (paddedRows context join columns candidates) := by
  simp [joinRows, kind, joinRow_padded context (.inl kind)]

/-- The rows that a right or full join adds: each candidate that no left row matches
({name}`unmatchedRight`), in candidate order, after the enclosing query's cells {lit}`outer` and
NULL in the other cells of the left width. -/
def unmatchedRows (context : EvalContext) (join : QuerySource) (width : Nat) (left candidates : List (List Value))
    (outer : List Value) : List (List Value) :=
  (unmatchedRight context left join candidates).map ((outer ++ List.replicate (width - outer.length) .null) ++ ·)

/-- Right join rule: for every context, right join, left width, left rows, source width, candidate
rows and enclosing cells, the joined rows are the {name}`matchedRows` of each left row, in left
order, then the {name}`unmatchedRows`: each candidate is kept, with NULL left cells when no left row
matches it. Proof sketch: {name}`joinRow_matched` gives the rows of each left row. -/
theorem joinRows_right (context : EvalContext) {join : QuerySource} (kind : join.kind = .right) (width : Nat)
    (left : List (List Value)) (columns : Nat) (candidates : List (List Value)) (outer : List Value) :
    joinRows context width left join columns candidates outer =
      left.flatMap (matchedRows context join candidates) ++ unmatchedRows context join width left candidates outer := by
  simp [joinRows, kind, joinRow_matched context (.inr kind), unmatchedRows]

/-- Full join rule: for every context, full join, left width, left rows, source width, candidate
rows and enclosing cells, the joined rows are the {name}`paddedRows` of each left row, in left
order, then the {name}`unmatchedRows`. Proof sketch: {name}`joinRow_padded` gives the rows of each
left row. -/
theorem joinRows_full (context : EvalContext) {join : QuerySource} (kind : join.kind = .full) (width : Nat)
    (left : List (List Value)) (columns : Nat) (candidates : List (List Value)) (outer : List Value) :
    joinRows context width left join columns candidates outer =
      left.flatMap (paddedRows context join columns candidates) ++ unmatchedRows context join width left candidates outer := by
  simp [joinRows, kind, joinRow_padded context (.inr kind), unmatchedRows]

/-- Inner join cardinality rule: for every context, inner join, widths, left rows, candidate rows
and enclosing cells, the number of joined rows is the sum, over the left rows, of the number of
candidates that match the left row. Proof sketch: {name}`joinRows_inner`; each left row gives one
row for each matching candidate. -/
theorem joinRows_inner_length (context : EvalContext) {join : QuerySource} (inner : join.kind = .inner) (width : Nat)
    (left : List (List Value)) (columns : Nat) (candidates : List (List Value)) (outer : List Value) :
    (joinRows context width left join columns candidates outer).length =
      (left.map fun row => candidates.countP fun cells => join.matches context (row ++ cells)).sum := by
  rw [joinRows_inner context inner]
  simp [matchedRows, List.length_flatMap, List.countP_eq_length_filter]

/-- Unique match rule: for every context, inner join, widths, left rows, candidate rows and
enclosing cells, when exactly one candidate matches each left row, the join has as many rows as the
left rows. Proof sketch: {name}`joinRows_inner_length` with a sum of ones. -/
theorem joinRows_inner_length_of_unique (context : EvalContext) {join : QuerySource} (inner : join.kind = .inner)
    (width : Nat) {left : List (List Value)} (columns : Nat) {candidates : List (List Value)} (outer : List Value)
    (unique : ∀ row ∈ left, (candidates.countP fun cells => join.matches context (row ++ cells)) = 1) :
    (joinRows context width left join columns candidates outer).length = left.length := by
  rw [joinRows_inner_length context inner, List.map_congr_left unique (g := fun _ => 1)]
  clear unique
  induction left with
  | nil => rfl
  | cons _ _ later => simp [later, Nat.add_comm]

/-! Certainty of a window that keeps every row. -/

/-- Unwindowed certainty rule: for every context, query without {lit}`OFFSET`, rows and choice of
complete rows, the window without {lit}`LIMIT` is certain ({name}`Query.windowCertain`): a window
that keeps every record has no cut. So a derived query without {lit}`LIMIT` and {lit}`OFFSET`
has certain complete rows in every order. -/
theorem Query.windowCertain_unwindowed (context : EvalContext) {query : Query} (noOffset : query.offset = 0)
    (rows : List (List Value)) (wholeRows : Bool) : query.windowCertain context rows none wholeRows = true := by
  simp [Query.windowCertain, noOffset, certainCut]

/-! The run of a simple subquery of one table for one row of an outer query (task 20261027). A subquery row is the
outer row followed by the cells of a row of the subquery's table, so a subquery reads the outer cells at their own
positions and its own cells after the width {lit}`outer` of the outer query. The module is general over the table
position, the width, an optional {lit}`WHERE` expression and the result expressions, so it covers
{lit}`SELECT c FROM u`, {lit}`SELECT 1 FROM u WHERE u.c = x`, a subquery with a {lit}`WHERE` clause, and any result
expression. It has no fact about a catalog. -/

/-- The rows of a subquery of one table for one outer row, before the condition: each row of the table in scan order after
the outer cells ({name}`outerCells`) of the width {lit}`outer`. -/
def joinedRows (outer : Nat) (outerRow : List Value) (table : Table) : List (List Value) :=
  (sourceRows table).map fun cells => outerCells outer outerRow ++ cells

/-- For every outer row, every database with the table at the position, every context and optional initial
database, the subquery {name}`Query.oneTable` run for the outer row has, as its rows, one row for each joined row
({name}`joinedRows`) that the condition keeps ({name}`conditionKeeps`), with the values of the result expressions; it
has no fault, and its rows are certain. The expressions read the outer cells followed by the cells of the table row.
The outer row can have any length: the subquery sees it cut or filled with NULL to the width {lit}`outer`. The premises
are that no expression has a fallible call ({lit}`plain`) and that none has a fault over the empty row and over each
joined row ({lit}`faultless`); a premise that fails is not assumed. Proof sketch: the source rows are the joined rows
({name}`Query.sourceAfter_first`); the query has no fault ({name}`Query.subqueryRun_of_faultless`); its result is
the filtered rows with the result expressions ({name}`Query.results_plain_unordered`). -/
theorem Query.oneTable_subqueryRun (context : EvalContext) (database : Database) (initial : Option Database)
    (position outer : Nat) (condition : Option Expr) (projections : List Expr) (names : List String) (table : Table)
    (outerRow : List Value) (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ projections, expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ projections, (expression.evaluate context row).2 = .none) :
    ((Query.oneTable position outer condition projections names).subqueryRun context database outerRow initial).rows =
        ((joinedRows outer outerRow table).filter (conditionKeeps condition context)).map (fun row =>
          projections.map (fun expression => expression.eval context row)) ∧
      ((Query.oneTable position outer condition projections names).subqueryRun context database outerRow
        initial).fault = .none ∧
      ((Query.oneTable position outer condition projections names).subqueryRun context database outerRow
        initial).rowsCertain = true := by
  have found := Query.sourceAfter_first context database initial (Query.oneTable position outer condition projections names)
    position table outerRow (by simp only [Query.oneTable_eq, Query.simple_eq] <;> rfl) present
  rw [Query.subqueryRun_of_faultless context database outerRow initial ?_ ?_ ?_ found rfl
    (List.all_eq_true.mpr fun expression inside => by
      rw [Query.oneTable_expressions] at inside
      simp [plain expression inside])
    (fun row member expression inside => by
      rw [Query.oneTable_expressions] at inside
      rw [Query.oneTable_eq, Query.simple_eq] at member
      exact faultless row member expression inside) ?_ ?_]
  all_goals simp only [Query.oneTable_eq, Query.simple_eq]
  all_goals try rfl
  refine ⟨?_, trivial, by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨Query.windowCertain_whole context rfl _ _, rfl⟩⟩
  rw [Query.results_plain_unordered context rfl rfl rfl rfl rfl rfl]
  unfold Query.rowOutput
  simp [filtered, joinedRows, Function.comp_def]
  rfl

/-! The usual syntactic form of the correlated condition of the filter laws (task 20261027): the comparison
{lit}`u.e = x` alone. The joined rows of a subquery start with the outer cells, so a column of the outer row has the same value in every joined
row. -/

/-- For every joined row of a subquery, the cell at a position inside the width {lit}`outer` is the cell of the outer
row. Proof sketch: the joined row starts with the outer cells ({name}`outerCells_getD`). -/
theorem joinedRows_getD_outer {outer : Nat} {outerRow row : List Value} {table : Table} {key : Nat}
    (member : row ∈ joinedRows outer outerRow table) (inside : key < outer) :
    row.getD key .null = outerRow.getD key .null := by
  obtain ⟨cells, _, rfl⟩ := List.mem_map.mp member
  rw [getD_append_of_lt _ _ (by rw [outerCells_length]; exact inside), outerCells_getD outer outerRow inside]

/-- For every joined row of a subquery and every column, there is a row of the table whose cell at the column is the
cell of the joined row at the position {lit}`outer + column`. Proof sketch: the joined row is the outer cells, which
have {lit}`outer` cells ({name}`outerCells_length`), followed by the cells of a table row. -/
theorem joinedRows_getD_cell {outer : Nat} {outerRow row : List Value} {table : Table}
    (member : row ∈ joinedRows outer outerRow table) (column : Nat) :
    ∃ cells ∈ sourceRows table, row.getD (outer + column) .null = cells.getD column .null := by
  obtain ⟨cells, inRows, rfl⟩ := List.mem_map.mp member
  refine ⟨cells, inRows, ?_⟩
  have := getD_append_length_add (outerCells outer outerRow) cells column .null
  rwa [outerCells_length] at this

end Belay.Sqlite.Model.Resolved
