module

public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! Frame and row-storage lemmas for unique keys. Statement proofs use these facts with
{lit}`Effect.Satisfies Database.KeysUnique` to cover successful writes and partial FAIL writes. -/

namespace Belay.Sqlite.Model

/-- The frame lemma for one table, for every two lists of keys and two tables: if the first
table satisfies {name}`Table.KeysUnique` for the first keys, the second table has the same rows,
and each key of the second list is in the first list, then the second table satisfies
{name}`Table.KeysUnique` for the second keys. The catalog entries of the tables can differ:
the atom reads only the rows and the keys. Proof sketch: each key of the second list is a key of
the first, and the rows are the same. -/
theorem Table.KeysUnique.frame {keys kept : List UniqueKey} {table other : Table} (unique : table.KeysUnique keys)
    (rows : other.rows = table.rows) (subset : ∀ key ∈ kept, key ∈ keys) : other.KeysUnique kept :=
  fun key member => rows ▸ unique key (subset key member)

/-- The frame lemma for a table of a database, for every two databases, two positions and two
tables: if the first database satisfies {name}`Database.KeysUnique`, it has the first table at
the old position, the second table has the rows of the first, and each unique key of the new
position in the second catalog ({name}`Catalog.uniqueKeys`) is a unique key of the old position
in the first catalog, then the second table satisfies {name}`Table.KeysUnique` for the keys of
the new position in the second catalog. The second database need not have the table at the new
position; a statement that moves a table (DROP) and one that keeps it at its position use the
same lemma. Proof sketch: {name}`Table.KeysUnique.frame` of the atom at the old position. -/
theorem Database.KeysUnique.frame {before after : Database} (unique : before.KeysUnique) {position old : Nat}
    {table earlier : Table} (found : before.table old = some earlier) (rows : table.rows = earlier.rows)
    (keys : ∀ key ∈ after.catalog.uniqueKeys position table.shape, key ∈ before.catalog.uniqueKeys old earlier.shape) :
    table.KeysUnique (after.catalog.uniqueKeys position table.shape) :=
  ((Database.EveryTable_iff _ _).mp unique old earlier found).frame rows keys

/-- For every keys and two tables: if the first table satisfies {name}`Table.KeysUnique` for
the keys and the rows of the second are a sublist of the rows of the first, the second
satisfies it too. A DELETE stores such a sublist. Proof sketch: a pairwise property of a list
holds for each of its sublists. -/
theorem Table.KeysUnique.sublist {keys : List UniqueKey} {table other : Table} (unique : table.KeysUnique keys)
    (sublist : other.rows.Sublist table.rows) : other.KeysUnique keys :=
  fun key member => (unique key member).sublist sublist

/-- For every database, position, table and rows: if the database satisfies
{name}`Database.KeysUnique`, it has the table at the position, and the table with the rows
satisfies {name}`Table.KeysUnique` for the unique keys of the position
({name}`Catalog.uniqueKeys`), then the database after {name}`Database.setRows` with the rows at
the position satisfies {name}`Database.KeysUnique`. Proof sketch: apply {name}`Database.Every.setRows` with the fact that uses
the catalog-selected keys at each position. The general fact covers missing row lists. -/
theorem Database.KeysUnique.setRows {database : Database} (unique : database.KeysUnique) {target : Nat} {table : Table}
    (found : database.table target = some table) {rows : List Row}
    (stored : ({ table with rows } : Table).KeysUnique (database.catalog.uniqueKeys target table.shape)) :
    (database.setRows target rows).KeysUnique :=
  Database.Every.setRows (fact := fun catalog position table =>
    table.KeysUnique (catalog.uniqueKeys position table.shape)) unique found stored

/-! The table fact that gives the row engine's "keys unique" atom the facts needed for
row writes: sublists preserve key uniqueness, and checked writes establish it. -/

/-- The fact of a table that {name}`Database.KeysUnique` says of each table: it satisfies
{name}`Table.KeysUnique` for the unique keys of its position ({name}`Catalog.uniqueKeys`). -/
def Table.keysUniqueFact (catalog : Catalog) (position : Nat) (table : Table) : Prop :=
  table.KeysUnique (catalog.uniqueKeys position table.shape)

/-- "Keys unique" has the facts of {name}`TableFacts`. Proof sketch: a sublist with the same entry
keeps the keys unique ({name}`Table.KeysUnique.sublist`); a table that passes
{name}`LiteralData.constraints` has them by {name}`Table.constraints_iff`. -/
theorem keysUniqueFacts : TableFacts Table.keysUniqueFact where
  sublist catalog position table other unique same sub := by
    unfold Table.keysUniqueFact at *
    rw [same]
    exact unique.sublist sub
  constraints catalog position table passed :=
    ((Table.constraints_iff _ table).mp (Bool.and_eq_true_iff.mp passed).1).2.2.2

/-- Key uniqueness is the row engine's per-table fact at every position.
Proof sketch: expand the fact and the quantified predicate. -/
theorem Database.keysUnique_iff_every (database : Database) :
    database.KeysUnique ↔ database.Every Table.keysUniqueFact := by rfl

/-! The lookup lemma of the atom "keys unique" (ADR 0022, slice 2; ADR 0017, S4): in a table
whose keys are unique, at most one row conflicts with a probe row on a unique key, so a lookup by
a unique key gives at most one row. It needs that a conflict ({lit}`LiteralData.keyEqual`) is
symmetric and transitive, which follows from the comparison of a collation
({lit}`Collation.compare`, a {lit}`Std.TransCmp`). -/

namespace LiteralData

/-- For every key and two rows, {name}`keyEqual` is {lean}`true` exactly when all of these hold:
* the key applies to the first row ({name}`keyApplies`);
* the key applies to the second row;
* for every term of the key, both rows have a value of the term ({name}`termValue`), and the two
  values conflict under the term's collation ({name}`keyCellsEqual`).

Proof sketch: unfold {name}`keyEqual` and split on whether each term has a value in each row. -/
theorem keyEqual_iff (key : UniqueKey) (first second : Row) :
    keyEqual key first second = true ↔ keyApplies key first = true ∧ keyApplies key second = true ∧
      ∀ term ∈ key.terms, ∃ a b, termValue first term.term = some a ∧ termValue second term.term = some b ∧
        keyCellsEqual a b term.collation = true := by
  simp only [keyEqual, Bool.and_eq_true, List.all_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun term => imp_congr_right fun _ => ?_
  cases termValue first term.term <;> cases termValue second term.term <;> simp

/-- For every key and two rows: if the first conflicts with the second on the key
({name}`keyEqual`), the second conflicts with the first. Proof sketch: {name}`keyEqual_iff`
and {name}`keyCellsEqual_symm` for each term. -/
theorem keyEqual_symm {key : UniqueKey} {first second : Row} (equal : keyEqual key first second = true) :
    keyEqual key second first = true := by
  rw [keyEqual_iff] at equal ⊢
  refine ⟨equal.2.1, equal.1, fun term member => ?_⟩
  obtain ⟨a, b, atFirst, atSecond, cells⟩ := equal.2.2 term member
  exact ⟨b, a, atSecond, atFirst, keyCellsEqual_symm cells⟩

/-- For every key and three rows: if the first conflicts with the second and the second with
the third on the key ({name}`keyEqual`), the first conflicts with the third. Proof sketch:
{name}`keyEqual_iff`; the value of each term in the second row is the same in both conflicts,
and {name}`keyCellsEqual_trans` joins them. -/
theorem keyEqual_trans {key : UniqueKey} {first second third : Row} (left : keyEqual key first second = true)
    (right : keyEqual key second third = true) : keyEqual key first third = true := by
  rw [keyEqual_iff] at left right ⊢
  refine ⟨left.1, right.2.1, fun term member => ?_⟩
  obtain ⟨a, b, atFirst, atSecond, cells⟩ := left.2.2 term member
  obtain ⟨b', c, atSecond', atThird, cells'⟩ := right.2.2 term member
  rw [atSecond, Option.some.injEq] at atSecond'
  subst atSecond'
  exact ⟨a, c, atFirst, atThird, keyCellsEqual_trans cells cells'⟩

end LiteralData

/-- The lookup lemma, for every keys, table, key in the keys and probe row: if the table
satisfies {name}`Table.KeysUnique` for the keys, at most one row of the table conflicts with
the probe on the key ({name}`LiteralData.keyEqual`). The probe need not be a row of the table.
Proof sketch: two rows that conflict with the probe conflict with each other
({name}`LiteralData.keyEqual_symm`, {name}`LiteralData.keyEqual_trans`), which the atom
forbids for each pair of rows. -/
theorem Table.KeysUnique.lookup {keys : List UniqueKey} {table : Table} (unique : table.KeysUnique keys)
    {key : UniqueKey} (member : key ∈ keys) (probe : Row) :
    (table.rows.filter fun row => LiteralData.keyEqual key row probe).length ≤ 1 :=
  filter_length_le_one_of_pairwise <| (unique key member).imp fun {first second} distinct both =>
    absurd (LiteralData.keyEqual_trans both.1 (LiteralData.keyEqual_symm both.2)) (by simp [distinct])

/-- The lookup lemma for a database, for every database, position, table, key and probe row:
if the database satisfies {name}`Database.KeysUnique`, it has the table at the position, and the
key is a unique key of the position ({name}`Catalog.uniqueKeys`), then at most one row of the
table conflicts with the probe on the key ({name}`LiteralData.keyEqual`). Proof sketch:
{name}`Table.KeysUnique.lookup` of the atom at the position. -/
theorem Database.KeysUnique.lookup {database : Database} (unique : database.KeysUnique) {position : Nat}
    {table : Table} (found : database.table position = some table) {key : UniqueKey}
    (member : key ∈ database.catalog.uniqueKeys position table.shape) (probe : Row) :
    (table.rows.filter fun row => LiteralData.keyEqual key row probe).length ≤ 1 :=
  ((Database.EveryTable_iff _ _).mp unique position table found).lookup member probe

/-- For every key containing a column term, two rows that conflict on the key have equal
values in that column under the term's collation. Missing cells and NULLs cannot conflict.
Proof sketch: select the column term from {name}`LiteralData.keyEqual_iff`. -/
theorem LiteralData.keyEqual_column {key : UniqueKey} {first second : Row}
    {position : Nat} {collation : Collation}
    (member : { term := .column position, collation } ∈ key.terms)
    (conflict : keyEqual key first second = true) :
    collation.compare (first.values.getD position .null) (second.values.getD position .null) = .eq := by
  obtain ⟨a, b, atFirst, atSecond, equal⟩ := (keyEqual_iff _ _ _).mp conflict |>.2.2 _ member
  simp only [termValue_eq] at atFirst atSecond
  simp only [keyCellsEqual_iff] at equal
  simpa [List.getD_eq_getElem?_getD, atFirst, atSecond] using equal.2

/-- For every table and key containing the given column under the given collation, if no
pair of source rows has equal values in that column, no pair conflicts on the key. This
also covers a filtered or multicolumn key containing that term. Proof sketch: each conflict
would give an equal column pair; scan order is a permutation and key conflict is symmetric. -/
theorem LiteralData.uniqueRows_of_pairwise_column (table : Table) {key : UniqueKey}
    {position : Nat} {collation : Collation}
    (member : { term := .column position, collation } ∈ key.terms)
    (distinct : (Resolved.sourceRows table).Pairwise fun first second =>
      collation.compare (second.getD position .null) (first.getD position .null) ≠ .eq) :
    uniqueRows key table.rows = true := by
  rw [uniqueRows_iff]
  have scan : table.scanRows.Pairwise fun first second => keyEqual key first second = false := by
    rw [Resolved.sourceRows_eq, List.pairwise_map] at distinct
    apply distinct.imp
    intro first second unequal
    cases conflict : keyEqual key first second with
    | false => rfl
    | true => exact False.elim (unequal (keyEqual_column member (keyEqual_symm conflict)))
  apply (List.Perm.pairwise_iff (fun {first second} noConflict => ?_) table.scanRows_perm).mp scan
  cases conflict : keyEqual key second first with
  | false => rfl
  | true => have := keyEqual_symm conflict; simp [noConflict] at this

/-- For every table and key containing a column term, if grouping the source rows by that
column under the term's collation gives only groups of at most one row, the key has no
conflicting pair. This implication is one-way: GROUP BY combines NULLs, while a key lets
multiple NULLs pass. Proof sketch: {name}`Resolved.groups_short_iff_pairwise` gives distinct
column values, then {name}`LiteralData.uniqueRows_of_pairwise_column` excludes conflicts. -/
theorem LiteralData.uniqueRows_of_column_groups (table : Table) (context : Resolved.EvalContext)
    {key : UniqueKey} {position : Nat} {collation : Collation}
    (member : { term := .column position, collation } ∈ key.terms)
    (short : ∀ group ∈ Resolved.groups context [(.column position, collation)]
      (Resolved.sourceRows table), group.length ≤ 1) : uniqueRows key table.rows = true := by
  apply uniqueRows_of_pairwise_column table member
  have distinct := (Resolved.groups_short_iff_pairwise context [(.column position, collation)]
    (Resolved.sourceRows table)).mp short
  simpa [Resolved.sameGroup_single, Resolved.Expr.eval_column] using distinct

/-- The bound of a unique lookup, for every table, key and column: if the table satisfies {name}`Table.KeysUnique` for
the keys and {name}`Table.RowsStored`, the key is one of the keys with no filter and with one term, the column at
position {lit}`index`, under a collation, and a comparison {lit}`cell = value` has
* the affinity of the column ({lean}`some column.affinity`), so the value has no affinity of its own;
* the collation of the key term;
* a right operand that evaluates to the given cell in the given context for every list of cell values
  ({name}`Resolved.Expr.eval`), so it depends on no row;

then at most one stored row makes the comparison true ({name}`Resolved.truthy`), so
{name}`Resolved.countMatching` of the comparison is at most one. The lemma holds only for the collation of the key term: a column with {lit}`COLLATE NOCASE` and a unique index with
{lit}`COLLATE BINARY` can store {lit}`'a'` and {lit}`'A'`, and both match {lit}`c = 'a'`. The lemma does not cover a value with an affinity of its own. Proof sketch: two rows that make the comparison
true conflict on the key ({name}`Resolved.keyCellsEqual_of_accepted`), which the table forbids for rows in the list
({name}`filter_length_le_one_of_pairwise`). -/
theorem Table.KeysUnique.countMatching_le_one {keys : List UniqueKey} {table : Table}
    (unique : table.KeysUnique keys) (stored : table.RowsStored) {key : UniqueKey} (member : key ∈ keys)
    {index : Nat} {descending : Bool} {collation : Collation} {column : CatalogColumn}
    (columnAt : table.shape.columns[index]? = some column) (noFilter : key.filter = none)
    (oneTerm : key.terms = [{ term := .column index, descending, collation }])
    (context : Resolved.EvalContext) (value : Resolved.Expr) (cell : Value)
    (constant : ∀ row : List Value, value.eval context row = cell) :
    Resolved.countMatching context
      (some (.compare .eq (some column.affinity) (.column index) value collation)) table ≤ 1 := by
  rw [Table.RowsStored_iff_forall] at stored
  rw [Resolved.countMatching_eq]
  refine filter_length_le_one_of_pairwise ((unique key member).imp_of_mem fun {first second} firstMember secondMember distinct both => ?_)
  simp only [Option.all_some] at both
  simp only [Resolved.Expr.eval_compare, Resolved.Expr.eval_column, constant] at both
  have cellAccepted := Resolved.keyCellsEqual_of_accepted (affinity := some column.affinity) (collation := collation)
    (fun _ same => by obtain rfl := Option.some.inj same; exact (stored first firstMember).storedForm_getD columnAt)
    (fun _ same => by obtain rfl := Option.some.inj same; exact (stored second secondMember).storedForm_getD columnAt)
    both.1 both.2
  have present : ∀ row : Row, row.values.getD index .null ≠ .null →
      row.values[index]? = some (row.values.getD index .null) := fun row nonNull => by
    cases cellAt : row.values[index]? <;> simp_all [List.getD_eq_getElem?_getD]
  have nonNull := cellAccepted
  rw [LiteralData.keyCellsEqual_iff] at nonNull
  have firstCell := present first nonNull.1.1
  have secondCell := present second nonNull.1.2
  have conflict : LiteralData.keyEqual key first second = true := by
    unfold LiteralData.keyEqual
    simp only [noFilter, oneTerm, LiteralData.keyApplies_eq, List.all_cons, List.all_nil, LiteralData.termValue_eq,
      firstCell, secondCell, cellAccepted, Bool.and_true]
  simp [conflict] at distinct

end Belay.Sqlite.Model
