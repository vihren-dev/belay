module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-!
The bound of a unique lookup in a partial index (ADR 0017, S6). In a table whose keys are unique,
a partial unique index on a column with the filter {lit}`p` allows at most one row for which
{lit}`p` is true and the column equals a given value. The bound of
{lit}`Table.KeysUnique.countMatching_le_one` covers keys without a filter.
-/

namespace Belay.Sqlite.Model

/-- For every table, key with a filter and one column term, and condition: if the table satisfies
{name}`Table.KeysUnique` for the keys and {name}`Table.RowsStored`, the key is one of the keys, the condition
implies the filter of the key (as the key reads it, with the plain context), and the comparison
{lit}`cell = value` has the affinity of the column and the collation of the key term, with a right operand that
depends on no row, then at most one stored row makes {lit}`guard AND cell = value` true, so
{name}`Resolved.countMatching` of the conjunction is at most one. A row for which the guard is false is not counted,
but it may still be in the index and subject to it. Proof sketch: two rows that make the conjunction true are in the index
({lit}`restricts`) and conflict on the key ({name}`Resolved.keyCellsEqual_of_accepted`), which the table forbids
for rows in the list ({name}`filter_length_le_one_of_pairwise`). -/
theorem Table.KeysUnique.countMatching_partial_le_one {keys : List UniqueKey} {table : Table}
    (unique : table.KeysUnique keys) (stored : table.RowsStored) {key : UniqueKey} (member : key ∈ keys)
    {index : Nat} {descending : Bool} {collation : Collation} {column : CatalogColumn}
    (columnAt : table.shape.columns[index]? = some column) {filter : Resolved.Expr}
    (filtered : key.filter = some filter)
    (oneTerm : key.terms = [{ term := .column index, descending, collation }])
    (context : Resolved.EvalContext) (guard value : Resolved.Expr) (cell : Value)
    (restricts : ∀ row : List Value, Resolved.truthy (guard.eval context row) = true →
      Resolved.truthy (filter.eval (.plain 0) row) = true)
    (constant : ∀ row : List Value, value.eval context row = cell) :
    Resolved.countMatching context
      (some (.and guard (.compare .eq (some column.affinity) (.column index) value collation))) table ≤ 1 := by
  rw [Table.RowsStored_iff_forall] at stored
  rw [Resolved.countMatching_eq]
  refine filter_length_le_one_of_pairwise ((unique key member).imp_of_mem fun {first second} firstMember secondMember distinct both => ?_)
  simp only [Option.all_some, Resolved.Expr.eval_and, Resolved.truthy_and, Bool.and_eq_true] at both
  obtain ⟨⟨firstGuard, firstEqual⟩, secondGuard, secondEqual⟩ := both
  simp only [Resolved.Expr.eval_compare, Resolved.Expr.eval_column, constant] at firstEqual secondEqual
  have cellAccepted := Resolved.keyCellsEqual_of_accepted (affinity := some column.affinity) (collation := collation)
    (fun _ same => by obtain rfl := Option.some.inj same; exact (stored first firstMember).storedForm_getD columnAt)
    (fun _ same => by obtain rfl := Option.some.inj same; exact (stored second secondMember).storedForm_getD columnAt)
    firstEqual secondEqual
  have present : ∀ row : Row, row.values.getD index .null ≠ .null →
      row.values[index]? = some (row.values.getD index .null) := fun row nonNull => by
    cases cellAt : row.values[index]? <;> simp_all [List.getD_eq_getElem?_getD]
  have nonNull := cellAccepted
  rw [LiteralData.keyCellsEqual_iff] at nonNull
  have firstCell := present first nonNull.1.1
  have secondCell := present second nonNull.1.2
  have conflict : LiteralData.keyEqual key first second = true := by
    unfold LiteralData.keyEqual
    simp only [LiteralData.keyApplies_eq, filtered, oneTerm, List.all_cons, List.all_nil, LiteralData.termValue_eq,
      firstCell, secondCell, cellAccepted, Bool.and_true, restricts _ firstGuard,
      restricts _ secondGuard]
  simp [conflict] at distinct

/-!
A unique index and a filtered duplicate-key query (ADR 0017, S6). A unique index on one column
with a filter {lit}`w` allows no two rows for which {lit}`w` is true and the column values are
equal under the collation of the index, when the column is NOT NULL. This is the table fact that
makes the query {lit}`SELECT c FROM t WHERE w GROUP BY k HAVING count(*) > 1` return no row: its
groups ({lit}`Resolved.keptRows` and {lit}`Resolved.groups`) have one row each.
-/

/-- For every table, keys, key, column position, collation, column, evaluation context and optional
guard: assume that all of these hold.
* The table satisfies {name}`Table.KeysUnique` for the keys, {name}`Table.RowsWide` and
  {name}`Table.NotNull`.
* The key is one of the keys, and its one term is the column at the position under the collation.
* The column at the position is declared NOT NULL.
* The guard implies the filter of the key: every row for which the guard is true (a missing guard is
  true) is a row for which the filter of the key is true (a missing filter is true), where the filter
  is read with the plain context.

Then no two rows of the table that the guard keeps ({name}`Resolved.keptRows` of
{name}`Resolved.sourceRows`, in scan order) have values at the position that compare equal under the
collation. A row for which the guard is false or NULL is not kept, so it can repeat a value. The
premises are checkable about a database: the first three hold in a valid database for a unique index
or UNIQUE constraint, and the guard is the {lit}`WHERE` of the query. Proof sketch: scan order is a
permutation of the rows ({name}`Table.scanRows_perm`) and a conflict is symmetric
({name}`LiteralData.keyEqual_symm`), so the pairwise fact of the table holds in scan order. Two kept
rows with equal values would conflict on the key: the filter is true for both, and both values are
present and not NULL. -/
theorem Table.KeysUnique.keptRows_pairwise {keys : List UniqueKey} {table : Table}
    (unique : table.KeysUnique keys) (wide : table.RowsWide) (notNull : table.NotNull)
    {key : UniqueKey} (member : key ∈ keys) {index : Nat} {descending : Bool} {collation : Collation}
    (oneTerm : key.terms = [{ term := .column index, descending, collation }])
    {column : CatalogColumn} (columnAt : table.shape.columns[index]? = some column)
    (declaredNotNull : column.notNull = true) (context : Resolved.EvalContext) (guard : Option Resolved.Expr)
    (restricts : ∀ row : List Value, (guard.all fun condition => Resolved.truthy (condition.eval context row)) = true →
      (key.filter.all fun filter => Resolved.truthy (filter.eval (.plain 0) row)) = true) :
    (Resolved.keptRows context guard (Resolved.sourceRows table)).Pairwise fun earlier later =>
      collation.compare (later.getD index .null) (earlier.getD index .null) ≠ .eq := by
  rw [Table.rowsWide_iff_forall] at wide
  rw [Table.NotNull_iff_forall] at notNull
  have symmetric : ∀ {first second : Row}, LiteralData.keyEqual key first second = false →
      LiteralData.keyEqual key second first = false := fun {first second} noConflict => by
    cases conflict : LiteralData.keyEqual key second first with
    | false => rfl
    | true => have := LiteralData.keyEqual_symm conflict; simp [noConflict] at this
  have scan := (List.Perm.pairwise_iff symmetric table.scanRows_perm).mpr (unique key member)
  have present : ∀ row ∈ table.scanRows, ∃ value, row.values[index]? = some value ∧ value ≠ .null := fun row inRows => by
    have inTable := table.scanRows_perm.mem_iff.mp inRows
    obtain ⟨value, atIndex⟩ : ∃ value, row.values[index]? = some value :=
      ⟨_, List.getElem?_eq_getElem (by have := wide row inTable; have := (List.getElem?_eq_some_iff.mp columnAt).1; omega)⟩
    exact ⟨value, atIndex, notNull row inTable index column value columnAt atIndex declaredNotNull⟩
  rw [Resolved.keptRows_sourceRows, List.pairwise_map, List.pairwise_filter]
  refine scan.imp_of_mem fun {first second} firstIn secondIn noConflict firstKept secondKept same => ?_
  obtain ⟨firstValue, firstAt, firstNonNull⟩ := present first firstIn
  obtain ⟨secondValue, secondAt, secondNonNull⟩ := present second secondIn
  have applies : ∀ row : Row, ((fun row => Option.all (fun condition =>
        Resolved.truthy (Resolved.Expr.eval context row condition)) guard) ∘ Row.values) row = true →
      LiteralData.keyApplies key row = true := fun row kept => by
    have := restricts row.values kept
    rw [LiteralData.keyApplies_eq]
    cases filter : key.filter <;> simp_all
  simp only [List.getD_eq_getElem?_getD, firstAt, secondAt, Option.getD_some] at same
  have conflict : LiteralData.keyEqual key first second = true := by
    rw [LiteralData.keyEqual_iff]
    refine ⟨applies first firstKept, applies second secondKept, fun term termMember => ?_⟩
    rw [oneTerm, List.mem_singleton] at termMember
    subst termMember
    refine ⟨firstValue, secondValue, ?_, ?_, ?_⟩
    · simpa only [LiteralData.termValue_eq] using firstAt
    · simpa only [LiteralData.termValue_eq] using secondAt
    rw [LiteralData.keyCellsEqual_iff]
    exact ⟨⟨firstNonNull, secondNonNull⟩, Std.OrientedCmp.eq_symm same⟩
  simp [conflict] at noConflict

/-! Pairwise separation and bounds on equality lookups for the unique keys
of a valid database (ADR 0017, S6). Both results take validity as a premise. -/

/-- For every valid database, table at a position, key of the unique keys of the catalog for that table, and
column of the table at an index: assume that the key has one term, which is the column at the index under a
collation, that the column is declared NOT NULL, and that the guard implies the filter of the key (a missing
guard is true, a missing filter is true, and the filter is read with the plain context). Then no two rows that
the guard keeps ({name}`Resolved.keptRows` of {name}`Resolved.sourceRows`, in scan order) have values at the index
that compare equal under the collation. Plain words: a valid database keeps its unique index, so a query that
looks for two kept rows with one value finds none. Proof sketch: the validity gives {name}`Table.KeysUnique`,
{name}`Table.RowsWide` and {name}`Table.NotNull` for the table, and
{name}`Table.KeysUnique.keptRows_pairwise` gives the claim. -/
theorem Database.Valid.keptRows_pairwise {database : Database} {profile : Profile} (valid : database.Valid profile)
    {position : Nat} {table : Table} (present : database.table position = some table)
    {key : UniqueKey} (member : key ∈ database.catalog.uniqueKeys position table.shape)
    {index : Nat} {descending : Bool} {collation : Collation}
    (oneTerm : key.terms = [{ term := .column index, descending, collation }])
    {column : CatalogColumn} (columnAt : table.shape.columns[index]? = some column)
    (declaredNotNull : column.notNull = true) (context : Resolved.EvalContext) (guard : Option Resolved.Expr)
    (restricts : ∀ row : List Value, (guard.all fun condition => Resolved.truthy (condition.eval context row)) = true →
      (key.filter.all fun filter => Resolved.truthy (filter.eval (.plain 0) row)) = true) :
    (Resolved.keptRows context guard (Resolved.sourceRows table)).Pairwise fun earlier later =>
      collation.compare (later.getD index .null) (earlier.getD index .null) ≠ .eq :=
  Table.KeysUnique.keptRows_pairwise ((Database.EveryTable_iff _ _).mp valid.unique position table present)
    ((Database.EveryTable_iff _ _).mp valid.admitted.rowsWide position table present) ((Database.EveryTable_iff _ _).mp valid.notNull position table present)
    member oneTerm columnAt declaredNotNull context guard restricts

/-- For every valid database, table at a position, key of the unique keys of the catalog for that table with
a filter and one term, and condition: assume that the term is the column at an index under a collation, that
the condition implies the filter of the key, and that the comparison {lit}`cell = value` has the affinity of
the column and the collation of the key term, with a right operand that depends on no row. Then at most one
row of the table makes {lit}`guard AND cell = value` true: {name}`Resolved.countMatching` of the conjunction is
at most one. Plain words: a valid database keeps its partial unique index, so at most one row that the guard
accepts has a given value. Proof sketch: the validity gives {name}`Table.KeysUnique` and
{name}`Table.RowsStored` for the table, and {name}`Table.KeysUnique.countMatching_partial_le_one` gives
the claim. -/
theorem Database.Valid.countMatching_partial_le_one {database : Database} {profile : Profile}
    (valid : database.Valid profile) {position : Nat} {table : Table} (present : database.table position = some table)
    {key : UniqueKey} (member : key ∈ database.catalog.uniqueKeys position table.shape)
    {index : Nat} {descending : Bool} {collation : Collation} {column : CatalogColumn}
    (columnAt : table.shape.columns[index]? = some column) {filter : Resolved.Expr}
    (filtered : key.filter = some filter)
    (oneTerm : key.terms = [{ term := .column index, descending, collation }])
    (context : Resolved.EvalContext) (guard value : Resolved.Expr) (cell : Value)
    (restricts : ∀ row : List Value, Resolved.truthy (guard.eval context row) = true →
      Resolved.truthy (filter.eval (.plain 0) row) = true)
    (constant : ∀ row : List Value, value.eval context row = cell) :
    Resolved.countMatching context
      (some (.and guard (.compare .eq (some column.affinity) (.column index) value collation))) table ≤ 1 :=
  Table.KeysUnique.countMatching_partial_le_one ((Database.EveryTable_iff _ _).mp valid.unique position table present)
    ((Database.EveryTable_iff _ _).mp valid.admitted.rowsStored position table present) member columnAt filtered oneTerm context guard value cell
    restricts constant

end Belay.Sqlite.Model
