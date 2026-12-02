import Belay.Sqlite.Model.Queries.Evaluation.PossibleResultsLaws
import Belay.Sqlite.Model.Queries.Evaluation.QueryLaws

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

namespace Belay.Sqlite.Model.Resolved

/-- For every window and list, the rows that the window takes ({name}`Bags.slice`) are a sublist
of the list. Proof sketch: a drop and a take of a drop are sublists. -/
theorem slice_sublist {α : Type} (skip : Nat) (keep : Option Nat) (items : List α) :
    (Bags.slice skip keep items).Sublist items := by
  cases keep with
  | none => exact List.drop_sublist _ _
  | some keep => exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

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

/-- For every context, query, rows, result that the model permits, list that the result permits
and row, the list has the row at most as often as the rows of the query's records
({name}`Query.uniqueRecords`). Proof sketch: a permutation keeps the counts, and a sublist has at
most the counts of its list. -/
theorem Query.count_le_of_mem_possibleResults {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Bags.Ranked (List Value)} {L : List (List Value)} (member : result ∈ query.possibleResults context rows)
    (arranged : result.arrange L) (row : List Value) :
    L.count row ≤ ((query.uniqueRecords context rows).map Prod.fst).count row := by
  obtain ⟨picked, sublist, perm⟩ := Query.exists_sublist_of_mem_possibleResults member arranged
  exact perm.count_eq row ▸ sublist.count_le row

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
  simpa [offset, limit, Bags.slice] using perm.map Prod.fst

/-- For every order that holds between any two items, inserting an item puts it at the end of the list. Proof
sketch: induction on the list; each leading item is at most the new item. -/
theorem insertStable_of_total {α : Type} (le : α → α → Bool) (always : ∀ a b, le a b = true) (item : α) :
    ∀ items : List α, Bags.insertStable le item items = items ++ [item]
  | [] => rfl
  | head :: tail => by simp [Bags.insertStable, always, insertStable_of_total le always item tail]

/-- For every order that holds between any two items, the stable sort keeps the list as it is. Proof sketch:
each step of the fold appends the next item ({name}`insertStable_of_total`). -/
theorem stableSort_of_total {α : Type} (le : α → α → Bool) (always : ∀ a b, le a b = true) (items : List α) :
    Bags.stableSort le items = items := by
  have step : ∀ (sorted items : List α), items.foldl (fun sorted item => Bags.insertStable le item sorted) sorted =
      sorted ++ items := by
    intro sorted items
    induction items generalizing sorted with
    | nil => simp
    | cons head tail ih => rw [List.foldl_cons, insertStable_of_total le always, ih, List.append_assoc,
        List.singleton_append]
  simpa [Bags.stableSort] using step [] items

end Belay.Sqlite.Model.Resolved
