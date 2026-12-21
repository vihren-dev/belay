module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectWindowRulesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults

public section

set_option doc.verso true

/-! The rules of the {lit}`order` and {lit}`window` phases of a query (ADR 0027, D1): every result
that the model permits ({name}`Belay.Sqlite.Model.Resolved.Query.possibleResults`) is the rows of
records in the order of the {lit}`ORDER BY` terms, which compare their sort values, not their
result rows: a sort key need not be a result column. The records are a permutation of a sublist
of the query's records. Records that the terms do not separate can come in any order, and a window
that cuts their tie group can take any of them, so tied rows need not be the same. Each rule reads
a list of rows that a result permits ({name}`Belay.Sqlite.Model.Bags.Ranked.arrange`). The rules that
depend on the window ({lit}`OFFSET` and {lit}`LIMIT`) are in the module
{lit}`Belay.Sqlite.Model.SelectWindowOrderRules`. -/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
