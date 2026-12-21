module

import Belay.Sqlite.Model.Bags.ChoiceLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectOrderRulesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults

public section

set_option doc.verso true

/-! The rules of the {lit}`order` and {lit}`window` phases of a query that depend on its window
({lit}`OFFSET` and {lit}`LIMIT`): without a window, a result is all the query's records in order; with
a window, the result has the length that the window takes; and the order rule in a form that applies
only to a query with a window, so that a procedure that applies every matching rule does not also give
the weaker fact for a query without one. -/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
