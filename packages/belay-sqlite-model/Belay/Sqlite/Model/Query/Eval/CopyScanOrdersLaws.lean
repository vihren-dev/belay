module

public import Belay.Sqlite.Model.Query.Eval.QueryEval

public import Belay.Sqlite.Model.Query.Eval.InsertSelectSource
import all Belay.Sqlite.Model.Query.Eval.InsertSelectSource
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.SourceScanOrders
public import Belay.Sqlite.Model.Query.Eval.SourceScanOrders
public import Belay.Sqlite.Model.Query.Eval.QueryResults

import all Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws

public section

set_option doc.verso true

/-! Every scan that SQLite can choose on a table with distinct rowids, including a
partial-index scan, gives exactly the rows of the table in some order. -/

namespace Belay.Sqlite.Model

/-- For every query without a filter, the filter contains no OR condition.
Substitution leaves an empty option to search.
Proof sketch: Substitute the absent filter in the disjunction test. -/
theorem Resolved.Query.hasOrCondition_of_filter_none (query : Resolved.Query)
    (absent : query.filter = none) : query.hasOrCondition = false := by
  simp [hasOrCondition, absent]

/-- In a list with distinct rowids, a rowid identifies its row. Proof sketch:
equal rowids occur at the same list position by uniqueness of the mapped list. -/
private theorem eq_of_same_rowid {rows : List Row} (unique : (rows.map Row.rowid).Nodup)
    {a b : Row} (ha : a ∈ rows) (hb : b ∈ rows) (same : a.rowid = b.rowid) : a = b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  have inside := (List.getElem?_eq_some_iff.mp hi).1
  have index := unique.eq_of_getElem?_eq (by simpa using inside)
    (show (rows.map Row.rowid)[i]? = (rows.map Row.rowid)[j]? by simp [List.getElem?_map, hi, hj, same])
  subst j
  exact Option.some.inj (hi.symm.trans hj)

/-- For every list of rows with distinct rowids, every list of index keys and every
optional filter, {name}`Table.indexOrder` is a permutation of the input ({name}`List.Perm`),
so it contains exactly the input rows, each once.
Proof sketch: the sort permutes the rows selected by the filter. The remaining
rows are exactly its complement, since a selected rowid identifies a unique row. -/
theorem Table.indexOrder_perm (rows : List Row) (keys : List IndexKey) (filter : Option Resolved.Expr)
    (unique : (rows.map Row.rowid).Nodup) : (Table.indexOrder rows keys filter).Perm rows := by
  let keep := fun row : Row => filter.all fun c => Resolved.truthy (c.eval (Resolved.EvalContext.plain 0) row.values)
  have held (row : Row) (m : row ∈ rows) : (rows.filter keep).any (·.rowid == row.rowid) = keep row := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨other, ⟨member, kept⟩, idEq⟩
      rwa [← eq_of_same_rowid unique member m idEq]
    · exact fun kept => ⟨row, ⟨m, kept⟩, rfl⟩
  unfold Table.indexOrder
  change (_ ++ rows.filter (fun row => !(rows.filter keep).any (·.rowid == row.rowid))).Perm rows
  rw [List.filter_congr (p := fun row => !(rows.filter keep).any (·.rowid == row.rowid))
    (q := fun row => !keep row) (fun row m => congrArg Bool.not (held row m))]
  exact ((Bags.stableSort_perm _ _).append_right _).trans (List.filter_append_perm keep rows)

/-- For every {name}`Catalog`, position and table with distinct rowids, each member
of {name}`Table.accessOrders` is a permutation of the table’s rows ({name}`List.Perm`). Proof
sketch: the scan has this property and each catalog index permutes the scan.
Discarding duplicate orders only removes members from the list of choices. -/
theorem Table.accessOrders_perm (catalog : Catalog) (position : Nat) (table : Table)
    (unique : (table.rows.map Row.rowid).Nodup) : ∀ order ∈ Table.accessOrders catalog position table,
    order.Perm table.rows := by
  unfold Table.accessOrders
  refine List.foldlRecOn (motive := fun (found : List (List Row)) => ∀ order ∈ found, order.Perm table.rows)
    _ _ (b := []) ?_ ?_
  · simp
  · intro found ih order member
    have perm : order.Perm table.rows := by
      rcases List.mem_cons.mp member with rfl | other
      · exact table.scanRows_perm
      · obtain ⟨⟨keys, filter⟩, _, rfl⟩ := List.mem_map.mp other
        exact (Table.indexOrder_perm _ keys filter
          ((table.scanRows_perm.map Row.rowid).nodup_iff.mpr unique)).trans table.scanRows_perm
    split
    · exact ih
    · simpa [List.mem_append] using fun o (m : o ∈ found ∨ o = order) => m.elim (ih o) (fun eq => eq ▸ perm)

/-- A cell at a position inside a row is the cell that {name}`List.getD` reads there. -/
private theorem getElem?_eq_some_getD (row : List Value) (position : Nat) (inside : position < row.length) :
    row[position]? = some (row.getD position .null) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
  rfl

/-- For every query that is no compound and has no {lit}`WHERE`, {lit}`DISTINCT`, aggregation,
{lit}`ORDER BY`, {lit}`OFFSET` or {lit}`LIMIT`, whose result columns are the first {lit}`width` columns of its
source, in order, every context and every rows that have {lit}`width` cells: the result rows of the query are
the rows. In plain words, {lit}`SELECT a, b, c FROM t` hands over the rows of {lit}`t` when {lit}`t` has these
three columns. Proof sketch: {name}`Resolved.Query.results_plain_unordered` with every row kept
({name}`Resolved.filtered_of_filter_none`); a row maps to the list of its own cells. -/
theorem Resolved.Query.results_copy {query : Resolved.Query} (single : query.compound = none)
    (noDistinct : query.distinct = none) (plain : query.aggregate = false) (unordered : query.orderBy = [])
    (noOffset : query.offset = 0) (noLimit : query.limit = none) (context : Resolved.EvalContext)
    (width : Nat) (noFilter : query.filter = none)
    (copies : query.columns = (List.range width).map fun position => .scalar (.column position))
    (rows : List (List Value)) (wide : ∀ row ∈ rows, row.length = width) : query.results context rows = rows := by
  rw [query.results_plain_unordered context single noDistinct plain unordered noOffset noLimit,
    Resolved.filtered_of_filter_none context noFilter]
  unfold Resolved.Query.rowOutput
  rw [copies]
  conv => rhs; rw [← List.map_id rows]
  apply List.map_congr_left
  intro row member
  simp only [List.map_map, Function.comp_def, id, Resolved.Expr.eval_column]
  have same : (List.range width).map (fun position => row.getD position .null) = row := by
    apply List.ext_getElem?
    intro position
    have length := wide row member
    by_cases inside : position < width
    · have cell := getElem?_eq_some_getD row position (by omega)
      simp only [List.getElem?_map, List.getElem?_range inside, Option.map_some]
      exact cell.symm
    · have outside : row.length ≤ position := by omega
      simp [inside, List.getElem?_eq_none outside]
  exact same

/-- The model's own row order is the first access order. Proof sketch: the fold can only append
further index orders, which preserves the head. -/
private theorem scanFirst (catalog : Catalog) (pos : Nat) (table : Table) :
    ∃ rest, Table.accessOrders catalog pos table = table.scanRows :: rest := by
  let add := fun (found : List (List Row)) (order : List Row) =>
    if found.any (fun other => other.map (·.rowid) == order.map (·.rowid)) then found else found ++ [order]
  have keep (orders : List (List Row)) (tail : List (List Row)) :
      ∃ rest, orders.foldl add (table.scanRows :: tail) = table.scanRows :: rest := by
    induction orders generalizing tail with
    | nil => exact ⟨tail, rfl⟩
    | cons head rest ih =>
      unfold List.foldl
      dsimp only [add]
      split
      · exact ih tail
      · exact ih (tail ++ [head])
  exact keep _ []


/-- Scans enumerate the table order first. Proof sketch: project the head
of the list supplied by the access-order fold. -/
theorem Table.accessOrders_head (catalog : Catalog) (pos : Nat) (table : Table) :
    (Table.accessOrders catalog pos table).head? = some table.scanRows := by
  obtain ⟨_, orders⟩ := scanFirst catalog pos table
  rw [orders]
  rfl

end Belay.Sqlite.Model
