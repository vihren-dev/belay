import Belay.Sqlite.Model.Queries.Evaluation.QueryEval

set_option doc.verso true

/-! The laws of query evaluation that ADR 0012 requires: the filter keeps exactly
the rows whose condition is true, the {lit}`ORDER BY` result is a sorted permutation
of its input, the window has the length that {lit}`OFFSET` and {lit}`LIMIT` give, and
{lit}`COUNT(*)` counts the rows of a group. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every transitive comparison and every key function, comparing the keys is
again a transitive comparison. The proof applies the orientation and transitivity
laws of the original comparison to the keys of the compared values. -/
theorem transCmp_on {cmp : β → β → Ordering} [Std.TransCmp cmp] (key : α → β) :
    Std.TransCmp (fun a b => cmp (key a) (key b)) where
  eq_swap := Std.OrientedCmp.eq_swap
  isLE_trans first second := Std.TransCmp.isLE_trans first second

/-- For both directions and every collation, {name}`compareTerm` is a transitive
comparison: ascending, it is {name}`Collation.compare`; descending, its opposite. -/
theorem compareTerm_transCmp (descending : Bool) (collation : Collation) :
    Std.TransCmp (compareTerm descending collation) := by
  cases descending
  · have equal : compareTerm false collation = collation.compare := by funext a b; simp [compareTerm]
    rw [equal]; exact inferInstance
  · have equal : compareTerm true collation = fun a b => collation.compare b a := by
      funext a b; simp [compareTerm]
    rw [equal]; exact Std.TransCmp.opposite

/-- For every list of directions with collations, {name}`compareSort` is a transitive
comparison of lists of sort values. The proof inducts over the terms: each step is the
lexicographic combination of the first term and the rest, by the core instance. -/
theorem compareSort_transCmp : ∀ orders : List (Bool × Collation), Std.TransCmp (compareSort orders)
  | [] => { eq_swap := by simp [compareSort], isLE_trans := by simp [compareSort] }
  | (descending, collation) :: orders => by
    have := compareTerm_transCmp descending collation
    have := compareSort_transCmp orders
    have := transCmp_on (cmp := compareTerm descending collation) (fun values : List Value => values.headD .null)
    have := transCmp_on (cmp := compareSort orders) (fun values : List Value => values.tail)
    have equal : compareSort ((descending, collation) :: orders) = compareLex
        (fun a b => compareTerm descending collation (a.headD .null) (b.headD .null))
        (fun a b => compareSort orders a.tail b.tail) := by
      funext a b; simp [compareSort, compareLex]
    rw [equal]; exact inferInstance

/-- For every list of directions and records, the sorted records are a permutation
of the records: the sort neither adds, drops nor repeats a record. -/
theorem sort_perm (directions : List (Bool × Collation)) (items : List Record) :
    (Bags.stableSort (fun a b => (compareSort directions a.2 b.2).isLE) items).Perm items :=
  Bags.stableSort_perm _ _

/-- For every list of directions and records, the sorted records are in order:
each record compares as less than or equal to every later record by the
{lit}`ORDER BY` terms. The proof uses {name}`Bags.stableSort_sorted` with the
transitivity and totality of {name}`compareSort`. -/
theorem sort_sorted (directions : List (Bool × Collation)) (items : List Record) :
    (Bags.stableSort (fun a b => (compareSort directions a.2 b.2).isLE) items).Pairwise
      fun a b => (compareSort directions a.2 b.2).isLE := by
  have := compareSort_transCmp directions
  apply Bags.stableSort_sorted
  · intro a b c first second
    exact Std.TransCmp.isLE_trans first second
  · intro a b
    rw [Std.OrientedCmp.eq_swap (cmp := compareSort directions) (a := b.2)]
    cases compareSort directions a.2 b.2 <;> rfl

/-- For every evaluation context, query and list of rows, a row is in {name}`filtered`
exactly when it is in the list and the {lit}`WHERE` condition, if any, is true for it in
the context. -/
theorem mem_filtered (context : EvalContext) (query : Query) (rows : List (List Value)) (row : List Value) :
    row ∈ filtered context query rows ↔
      row ∈ rows ∧ query.filter.all (fun condition => truthy (condition.eval context row)) = true := by
  simp [filtered]

/-- For every list of records, offset and limit, the window keeps the records after
the first {lit}`offset`, at most {lit}`limit` of them: its length is the smaller of
the limit and the number of records after the offset. -/
theorem window_length (items : List Record) (offset limit : Nat) :
    ((items.drop offset).take limit).length = min limit (items.length - offset) := by
  simp

/-- For every evaluation context and group of rows, {lit}`COUNT(*)` is the number of rows
in the group. -/
theorem countRows_eval (context : EvalContext) (group : List (List Value)) :
    Aggregate.countRows.eval context group = .integer group.length := rfl

end Belay.Sqlite.Model.Resolved

namespace Belay.Sqlite.Model.Table

/-- For every table, the rows of a full scan ({name}`scanRows`) are a
permutation of its rows, in rowid or in key order. Proof sketch: both branches of the scan
are a {name}`Bags.stableSort` of the rows, which {name}`Bags.stableSort_perm` permutes. -/
theorem scanRows_perm (table : Table) : table.scanRows.Perm table.rows := by
  unfold Table.scanRows
  split <;> exact Bags.stableSort_perm _ _

open scoped _root_.List in
/-- For every table and row predicate, scanning the filtered table returns a permutation of
the rows kept by filtering the scan. Proof sketch: apply {name}`Table.scanRows_perm` to both tables. -/
theorem scan_filterRows (table : Table) (keep : Row → Bool) :
    (table.filterRows keep).scanRows ~ table.scanRows.filter keep :=
  (table.filterRows keep).scanRows_perm.trans (table.scanRows_perm.filter keep).symm

end Belay.Sqlite.Model.Table
