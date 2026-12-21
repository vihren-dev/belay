module

import Belay.Sqlite.Model.Bags.FilterLengthLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.LiteralPreservationLaws
import Belay.Sqlite.Model.Expressions.ExprEvalLaws
import Belay.Sqlite.Model.Query.Calm.RowCheckLaws
import Belay.Sqlite.Model.Query.Eval.CountMatchingLaws
import all Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
public import Belay.Sqlite.Model.Query.Eval.CountOfLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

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
