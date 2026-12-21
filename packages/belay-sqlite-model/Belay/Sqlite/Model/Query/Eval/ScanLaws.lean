module

public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Bags.CollectionLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Query.Steps.WindowZeroLaws

public section

set_option doc.verso true

/-! The result and errors of SELECT queries without fallible calls. -/

namespace Belay.Sqlite.Model

namespace Resolved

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
    exact Expr.literal_fault ..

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
the comparison holds for every pair, so {name}`Bags.Ranked.unordered_results` applies. -/
theorem Query.possibleResults_unordered (context : EvalContext) {query : Query} (unordered : query.orderBy = [])
    (noOffset : query.offset = 0) (noLimit : query.limit = none) (rows : List (List Value)) :
    query.possibleResults context rows = [Bags.Ranked.canon [Bags.Bag.ofList (query.results context rows)]] := by
  have always : ∀ a b, query.recordOrder a b = true := by simp [Query.recordOrder, unordered, compareSort]
  have sorted : Bags.stableSort query.recordOrder (query.uniqueRecords context rows) = query.uniqueRecords context rows :=
    stableSort_of_total _ always _
  have results : query.results context rows = (query.uniqueRecords context rows).map Prod.fst := by
    rw [Query.results_slice, sorted]
    simp [noOffset, noLimit, Bags.slice_none]
  unfold Query.possibleResults Query.tieGroupRows
  rw [results, noOffset, noLimit]
  exact Bags.Ranked.unordered_results _ always Prod.fst _

end Resolved

/-! Scan membership and matching row counts after an insertion. -/

/-- For every table, the rows of a scan ({lit}`Resolved.sourceRows`) are a permutation of the
cells of its rows. Proof sketch: a scan is a permutation of the rows ({lit}`Table.scanRows_perm`). -/
theorem sourceRows_perm (table : Table) : (Resolved.sourceRows table).Perm (table.rows.map Row.values) := by
  unfold Resolved.sourceRows
  exact table.scanRows_perm.map _

/-- For every table and list of cells, the cells are a scanned row exactly when some stored row has
them. Proof sketch: {name}`sourceRows_perm` keeps membership. -/
theorem mem_sourceRows_iff (table : Table) (values : List Value) :
    values ∈ Resolved.sourceRows table ↔ ∃ row ∈ table.rows, row.values = values := by
  rw [(sourceRows_perm table).mem_iff]
  simp

/-- For every context, condition, table and row: if the condition is true for no scanned row of
the table and true for the cells of the new row, then it is true for exactly one scanned row of
the table with the new row appended ({lit}`Resolved.countMatching`). Proof sketch: the scan of the
longer table is a permutation of the old cells and the new cells; the filter of the old cells is
empty and the filter of the new cell list keeps it. -/
theorem countMatching_appended (context : Resolved.EvalContext) (condition : Option Resolved.Expr)
    (table : Table) (row : Row)
    (unmatched : ∀ values ∈ Resolved.sourceRows table,
      condition.all (fun expression => Resolved.truthy (expression.eval context values)) = false)
    (appendedMatches : condition.all (fun expression => Resolved.truthy (expression.eval context row.values)) = true) :
    Resolved.countMatching context condition { table with rows := table.rows ++ [row] } = 1 := by
  unfold Resolved.countMatching
  have perm := (sourceRows_perm { table with rows := table.rows ++ [row] }).filter
    (fun values => condition.all fun expression => Resolved.truthy (expression.eval context values))
  rw [perm.length_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, List.filter_append]
  have empty : (table.rows.map Row.values).filter
      (fun values => condition.all fun expression => Resolved.truthy (expression.eval context values)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro values mem
    have := unmatched values ((mem_sourceRows_iff table values).2 (by simpa using mem))
    simp [this]
  rw [empty]
  simp [appendedMatches]

namespace Resolved

/-- For every context and input, a query without ORDER BY does not prescribe a total
order. Proof sketch: the first test requires an ordering term. -/
theorem Query.totallyOrdered_of_unordered {query : Query} (context : EvalContext)
    (rows : List (List Value)) (unordered : query.orderBy = []) :
    query.totallyOrdered context rows = false := by
  simp [Query.totallyOrdered, unordered]

/-- For every context and input, a query without DISTINCT needs no choice of a
representative record. Proof sketch: the absent collations branch returns true. -/
theorem Query.distinctRecordsCertain_of_none {query : Query} (context : EvalContext)
    (rows : List (List Value)) (plain : query.distinct = none) :
    query.distinctRecordsCertain context rows = true := by
  simp [Query.distinctRecordsCertain, plain]

/-- For every context, input and certificate, a nonaggregate query cannot report
aggregate overflow. Proof sketch: the aggregate flag guards all group checks. -/
theorem Query.fails_of_nonaggregate {query : Query} (context : EvalContext)
    (rows : List (List Value)) (plain : query.aggregate = false) (certificate : BlockCertificate := {}) :
    query.fails context rows certificate = false := by
  simp [Query.fails, plain]

/-- Every table contributes the values of its rows in scan order to a plain source.
Proof sketch: unfold the projection from stored rows. -/
theorem sourceRows_eq (table : Table) : sourceRows table = table.scanRows.map Row.values := by rfl

/-- For every table with a rowid alias at a position, whose rows all have their alias cell equal to their rowid
({name}`Table.RowsAliased`), and every row of the table as a source row ({name}`sourceRows`): the cell at the position
is an integer. Proof sketch: the source row is the values of a row of the table (the scan order permutes the rows,
{name}`Table.scanRows_perm`), and the alias cell of that row is its rowid. -/
theorem sourceRows_alias_cell (table : Table) (position : Nat) (alias : table.shape.rowidAlias = some position)
    (aliased : table.RowsAliased) (row : List Value) (member : row ∈ sourceRows table) :
    ∃ number : Int, row.getD position .null = .integer number := by
  obtain ⟨found, inScan, rfl⟩ := List.mem_map.mp member
  have inRows := table.scanRows_perm.subset inScan
  have aliasedRow := (Table.RowsAliased_iff_forall table).mp aliased found inRows
  have cell := (Row.Aliased_iff _ _).mp aliasedRow position alias
  exact ⟨found.rowid, by simp [List.getD_eq_getElem?_getD, cell]⟩

end Resolved

/-! Access orders for a scan without indexes. -/

/-- For every table and catalog whose access keys all give the rows of the table in the order of its scan
(comparing the rowids), the table has one access order, the scan ({name}`Table.accessOrders`). For example, a
table with no index and no key besides its scan has the one order. Proof sketch: the fold of
{name}`Table.accessOrders` keeps the list with the scan alone whenever the next order has the rowids of the
scan. -/
theorem Table.accessOrders_single (catalog : Catalog) (position : Nat) (table : Table)
    (same : ∀ access ∈ catalog.accessKeys position table.shape,
      (Table.indexOrder table.scanRows access.1 access.2).map Row.rowid = table.scanRows.map Row.rowid) :
    Table.accessOrders catalog position table = [table.scanRows] := by
  unfold Table.accessOrders
  simp only [List.foldl_cons]
  have step : ∀ (orders : List (List Row)), (∀ order ∈ orders, order.map Row.rowid = table.scanRows.map Row.rowid) →
      orders.foldl (fun found order => if found.any (fun other => other.map (·.rowid) == order.map (·.rowid)) then found
        else found ++ [order]) [table.scanRows] = [table.scanRows] := by
    intro orders
    induction orders with
    | nil => intro _; rfl
    | cons order rest ih =>
      intro every
      simp only [List.foldl_cons, List.any_cons, List.any_nil, Bool.or_false]
      rw [every order (List.mem_cons_self ..)]
      simp only [beq_self_eq_true, ite_true]
      exact ih fun other member => every other (List.mem_cons_of_mem _ member)
  have rowids : ∀ order ∈ (catalog.accessKeys position table.shape).map
      fun (keys, filter) => Table.indexOrder table.scanRows keys filter, order.map Row.rowid = table.scanRows.map Row.rowid := by
    intro order member
    obtain ⟨access, accessMember, rfl⟩ := List.mem_map.mp member
    exact same access accessMember
  simp only [List.any_nil, Bool.false_eq_true, ite_false, List.nil_append]
  exact step _ rowids

/-! Every scan that SQLite can choose on a table with distinct rowids, including a
partial-index scan, gives exactly the rows of the table in some order. -/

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

/-! The full scan of a table whose rows are mapped by a function (ADR 0017, S6). A migration that
rewrites each row of a table, for example by appending a derived cell, keeps the scan order when the
rewrite keeps each rowid and each primary-key cell. Then the scan of the new table is the scan of
the old table with the same rewrite. The stable sort that gives the scan order commutes with the map
when the comparison on the mapped items agrees with the comparison on the old items. -/

open Resolved

/-- For every table, shape and row map: if the shape has the same {lit}`WITHOUT ROWID` mode, primary key
and key direction as the table; the map keeps the rowid of each row; the key columns of the shape have the
collations of the key columns of the table; and the map keeps each primary-key cell of each row, then the
full scan ({name}`Table.scanRows`) of the table with the shape and the mapped rows is the scan of the table
with the map applied. In plain words, a rewrite that keeps rowids and key cells keeps the scan order, for a
rowid table and for a {lit}`WITHOUT ROWID` table, whatever the order of the stored rows. Proof sketch: the
scan is a stable sort; the comparison of two mapped rows is the comparison of the old rows because it reads
only the rowid, or the key cells with the directions and collations, and {name}`stableSort_map` commutes the
sort with the map. -/
theorem Table.scanRows_map (table : Table) (shape : CatalogTable) (transform : Row → Row)
    (mode : shape.withoutRowid = table.shape.withoutRowid)
    (key : shape.primaryKey = table.shape.primaryKey)
    (direction : shape.primaryKeyDescending = table.shape.primaryKeyDescending)
    (collations : ∀ position ∈ table.shape.primaryKey,
      shape.columns[position]?.map (·.collation) = table.shape.columns[position]?.map (·.collation))
    (rowids : ∀ row ∈ table.rows, (transform row).rowid = row.rowid)
    (cells : ∀ row ∈ table.rows, ∀ position ∈ table.shape.primaryKey,
      (transform row).values.getD position .null = row.values.getD position .null) :
    ({ shape, rows := table.rows.map transform } : Table).scanRows = table.scanRows.map transform := by
  have directions : shape.primaryKey.map (fun position =>
      (shape.primaryKeyDescending, (shape.columns[position]?.map (·.collation)).getD .binary)) =
      table.shape.primaryKey.map (fun position =>
        (table.shape.primaryKeyDescending, (table.shape.columns[position]?.map (·.collation)).getD .binary)) := by
    rw [key, direction]
    apply List.map_congr_left
    intro position member
    rw [collations position member]
  unfold Table.scanRows
  simp only [mode]
  split
  · rw [directions]
    apply stableSort_map (fun row : Row => row ∈ table.rows) _ _ _ ?_ table.rows (fun _ member => member)
    intro first firstMember second secondMember
    have keyCells (row : Row) (member : row ∈ table.rows) :
        ({ shape, rows := table.rows.map transform } : Table).keyCells (transform row) = table.keyCells row := by
      simp only [Table.keyCells, key]
      exact List.map_congr_left fun position inKey => cells row member position inKey
    rw [keyCells first firstMember, keyCells second secondMember]
  · apply stableSort_map (fun row : Row => row ∈ table.rows) _ _ _ ?_ table.rows (fun _ member => member)
    intro first firstMember second secondMember
    rw [rowids first firstMember, rowids second secondMember]

/-- For every table, shape and row map under the premises of {name}`Table.scanRows_map`, the source rows
of the table with the shape and the mapped rows are the cells of the mapped scan of the table. Proof
sketch: {name}`Table.scanRows_map`, then the definition of {name}`sourceRows`. -/
theorem sourceRows_map (table : Table) (shape : CatalogTable) (transform : Row → Row)
    (mode : shape.withoutRowid = table.shape.withoutRowid)
    (key : shape.primaryKey = table.shape.primaryKey)
    (direction : shape.primaryKeyDescending = table.shape.primaryKeyDescending)
    (collations : ∀ position ∈ table.shape.primaryKey,
      shape.columns[position]?.map (·.collation) = table.shape.columns[position]?.map (·.collation))
    (rowids : ∀ row ∈ table.rows, (transform row).rowid = row.rowid)
    (cells : ∀ row ∈ table.rows, ∀ position ∈ table.shape.primaryKey,
      (transform row).values.getD position .null = row.values.getD position .null) :
    sourceRows ({ shape, rows := table.rows.map transform } : Table) =
      table.scanRows.map fun row => (transform row).values := by
  rw [sourceRows, Table.scanRows_map table shape transform mode key direction collations rowids cells,
    List.map_map]
  rfl

end Belay.Sqlite.Model
