import Belay.Sqlite.Model.Queries.Evaluation.SelectWindowRules
import Belay.Sqlite.Model.Queries.Evaluation.QueryPlainLaws
import Belay.Sqlite.Model.Queries.Evaluation.Subqueries

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- The plain query of the given sources, {lit}`WHERE` condition and result columns with their
names: it is not an aggregate query, and has no grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` or compound, and it reads no cell of an outer query. For example, the query of
{lit}`SELECT 1 FROM t WHERE p` is {lit}`Query.simple [QuerySource.first 0] (some p) [.scalar 1] ["1"]`. -/
def Query.simple (sources : List QuerySource) (filter : Option Expr) (columns : List Output) (names : List String) :
    Query :=
  { sources, filter, aggregate := false, groupBy := [], columns, names, orderBy := [], offset := 0, limit := none,
    limitParameter := none, offsetParameter := none, outer := 0, aggregates := [], having := none, distinct := none }

/-- The query {lit}`SELECT 1 WHERE c` of a resolved condition {lit}`c`: it has no source, the one result
column {lit}`1` named {lit}`"1"`, and no other clause. -/
abbrev Query.selectOneWhere (condition : Expr) : Query :=
  Query.simple [] (some condition) [.scalar (.literal (.integer 1))] ["1"]

/-- The expressions of {lit}`SELECT 1 WHERE c` are the condition and the literal 1. Proof sketch: the
definitions compute. -/
theorem Query.selectOneWhere_expressions (condition : Expr) :
    (Query.selectOneWhere condition).expressions = [condition, .literal (.integer 1)] := rfl

/-- For every context and condition whose evaluation over the row with no cells has no fault, every
expression of {lit}`SELECT 1 WHERE c` has none: the condition, and the literal 1. Proof sketch:
{name}`Query.selectOneWhere_expressions`; a literal has no fault. -/
theorem Query.selectOneWhere_faultless (context : EvalContext) (condition : Expr)
    (none : (condition.evaluate context []).2 = .none) :
    ∀ expression ∈ (Query.selectOneWhere condition).expressions, (expression.evaluate context []).2 = .none := by
  intro expression member
  rw [Query.selectOneWhere_expressions] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact none
  · simp only [List.mem_singleton] at member
    subst member
    rfl

/-- Whole window rule: for every context, query without {lit}`OFFSET`, rows and choice of complete
rows, the window without {lit}`LIMIT` is certain ({name}`Query.windowCertain`): it cuts nowhere.
Proof sketch: the cut at the start is certain ({name}`certainCut`), and no limit adds a cut. -/
theorem Query.windowCertain_whole (context : EvalContext) {query : Query} (noOffset : query.offset = 0)
    (rows : List (List Value)) (wholeRows : Bool) : query.windowCertain context rows none wholeRows = true := by
  simp [Query.windowCertain, noOffset, certainCut]

/-- Unordered result rule: for every context, query without {lit}`ORDER BY`, {lit}`OFFSET` and
{lit}`LIMIT`, and rows, the only result that the model permits ({name}`Query.possibleResults`) is
one bag of its result rows ({name}`Query.results`), in canonical form
({name}`Bags.Ranked.canon`). The query may aggregate, group or have {lit}`DISTINCT`. Proof sketch:
no term orders the records, so the sort keeps them ({name}`stableSort_of_total`) and they are one
tie group ({name}`Bags.Ranked.tieGroups_append`); the window takes the whole group, which is its
one choice ({name}`Bags.Bag.subBagsOf_length`). -/
theorem Query.possibleResults_unordered (context : EvalContext) {query : Query} (unordered : query.orderBy = [])
    (noOffset : query.offset = 0) (noLimit : query.limit = none) (rows : List (List Value)) :
    query.possibleResults context rows = [Bags.Ranked.canon [Bags.Bag.ofList (query.results context rows)]] := by
  have always : ∀ a b, query.recordOrder a b = true := by simp [Query.recordOrder, unordered, compareSort]
  have sorted : Bags.stableSort query.recordOrder (query.uniqueRecords context rows) = query.uniqueRecords context rows :=
    stableSort_of_total _ always _
  have results : query.results context rows = (query.uniqueRecords context rows).map Prod.fst := by
    rw [Query.results_slice, sorted]
    simp [noOffset, noLimit, Bags.slice]
  unfold Query.possibleResults Query.tieGroupRows Bags.Ranked.rankLists
  rw [sorted, results]
  by_cases empty : query.uniqueRecords context rows = []
  · rw [empty]
    rfl
  · have one : Bags.Ranked.tieGroups (Bags.Ranked.ties query.recordOrder) (query.uniqueRecords context rows) =
        [query.uniqueRecords context rows] := by
      simpa [Bags.Ranked.tieGroups] using Bags.Ranked.tieGroups_append (Bags.Ranked.ties query.recordOrder) [] _ empty
        (fun _ _ _ _ => by simp [Bags.Ranked.ties, always]) (by simp)
    have whole := Bags.Bag.subBagsOf_length ((query.uniqueRecords context rows).map Prod.fst)
    rw [one]
    rw [List.length_map] at whole
    simp [noOffset, noLimit, Bags.Ranked.windowResults, empty, whole]

end Belay.Sqlite.Model.Resolved
