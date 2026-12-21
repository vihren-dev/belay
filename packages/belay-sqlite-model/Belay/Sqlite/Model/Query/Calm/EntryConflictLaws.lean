module

public import Belay.Sqlite.Model.Query.Calm.RowChecks
import all Belay.Sqlite.Model.Query.Calm.RowChecks
public import Belay.Sqlite.Model.Query.Calm.IntegrityCheck
import all Belay.Sqlite.Model.Query.Calm.IntegrityCheck
import Belay.Sqlite.Model.Expressions.ComparisonOrderLaws

import Belay.Sqlite.Model.Query.Eval.QueryLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws

public section

set_option doc.verso true

/-! Compare index entries when a NOT NULL column cannot contain NULL. -/

namespace Belay.Sqlite.Model

/-- For every two values and collation, {name}`LiteralData.keyCellsEqual` does not depend on
the order of the values.
Proof sketch: the comparison is oriented ({lit}`Std.OrientedCmp.eq_swap`), so it is
{lean}`Ordering.eq` in one order exactly when in the other. -/
theorem keyCellsEqual_comm (first second : Value) (collation : Collation) :
    LiteralData.keyCellsEqual first second collation = LiteralData.keyCellsEqual second first collation := by
  unfold LiteralData.keyCellsEqual
  rw [Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := first)]
  cases collation.compare second first <;> cases (first != Value.null) <;> cases (second != Value.null) <;> rfl

/-- When the first row respects NOT NULL, an index conflict requires both rows
to pass the filter and every term to have equal non-NULL cells. A NULL term
in the first row must come from a nullable term, so it rules out a conflict. -/
theorem entryConflict_eq_cells (columns : List CatalogColumn) (key : UniqueKey) (first second : Row)
    (clean : ∀ position column, columns[position]? = some column → column.notNull = true →
      LiteralData.read first position ≠ some .null) :
    entryConflict columns key first second =
      (LiteralData.keyApplies key first && LiteralData.keyApplies key second &&
        key.terms.all fun term => match LiteralData.termValue first term.term, LiteralData.termValue second term.term with
          | some a, some b => LiteralData.keyCellsEqual a b term.collation
          | _, _ => false) := by
  have notNullTerm : ∀ term : KeyTerm, termNotNull columns term = true → LiteralData.termValue first term ≠ some .null := by
    intro term marked
    cases term with
    | column position =>
      simp only [termNotNull, Option.any_eq_true] at marked
      obtain ⟨column, found, notNull⟩ := marked
      exact clean position column found notNull
    | expression _ => simp [termNotNull] at marked
  unfold entryConflict entryHasNull
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_false]
  constructor
  · rintro ⟨⟨applies, noNull⟩, cells⟩
    refine ⟨applies, fun term member => ?_⟩
    have cell := cells term member
    have clear := noNull term member
    have marked := notNullTerm term.term
    revert cell clear marked
    cases termNotNull columns term.term <;> cases LiteralData.termValue first term.term with
    | none => cases LiteralData.termValue second term.term <;> simp
    | some cellOfFirst => cases LiteralData.termValue second term.term with
      | none => simp
      | some cellOfSecond =>
        by_cases firstNull : cellOfFirst = .null <;> by_cases secondNull : cellOfSecond = .null <;>
          simp [firstNull, secondNull, entryCellsEqual, LiteralData.keyCellsEqual]
  · rintro ⟨applies, cells⟩
    have notNullFirst : ∀ term ∈ key.terms, LiteralData.termValue first term.term ≠ some .null := by
      intro term member
      have cell := cells term member
      revert cell
      cases LiteralData.termValue first term.term with
      | none => simp
      | some cellOfFirst =>
        cases LiteralData.termValue second term.term <;> by_cases firstNull : cellOfFirst = .null <;>
          simp [firstNull, LiteralData.keyCellsEqual]
    refine ⟨⟨applies, fun term member => by simp [notNullFirst term member]⟩, fun term member => ?_⟩
    have cell := cells term member
    have notNull := notNullFirst term member
    revert cell notNull
    cases LiteralData.termValue first term.term with
    | none => simp
    | some cellOfFirst => cases LiteralData.termValue second term.term with
      | none => simp
      | some cellOfSecond =>
        by_cases firstNull : cellOfFirst = .null <;> by_cases secondNull : cellOfSecond = .null <;>
          simp [firstNull, secondNull, entryCellsEqual, LiteralData.keyCellsEqual]

/-- For every table with {name}`Table.NotNull` and every row of it: at each position with a NOT
NULL column, the cell of the row, if any, is not NULL.
Proof sketch: it is {name}`Table.NotNull` at the row with the NULL cell. -/
theorem Table.NotNull.clean {table : Table} (notNull : table.NotNull) {row : Row} (member : row ∈ table.rows) :
    ∀ position column, table.shape.columns[position]? = some column → column.notNull = true →
      LiteralData.read row position ≠ some .null :=
  fun position column found marked cell =>
    (Table.NotNull_iff_forall _).mp notNull row member position column .null found cell marked rfl

/-- For every table, index and two rows: the entry of the second row comes after the entry of
the first row when the second is later in the scan, or the entry of the first row comes after
the entry of the second row when the first is earlier in the scan ({name}`Table.entryFollows`).
Proof sketch: the comparison of the primary keys is oriented ({name}`Resolved.compareSort_transCmp`), so
when the second key is less than the first, the first is greater than the second. -/
theorem Table.entryFollows_total (table : Table) (checked : CheckedIndex) (first second : Row) :
    table.entryFollows checked first second true = true ∨ table.entryFollows checked second first false = true := by
  have swap : table.ascendingKeyOrder second first = (table.ascendingKeyOrder first second).swap := by
    unfold Table.ascendingKeyOrder
    have := Resolved.compareSort_transCmp (table.shape.primaryKey.map fun position =>
      (false, (table.shape.columns[position]?.map (·.collation)).getD .binary))
    exact Std.OrientedCmp.eq_swap
  unfold Table.entryFollows
  rw [swap]
  cases checked.ascendingTies <;> cases table.ascendingKeyOrder first second <;> simp [Ordering.swap]

/-- The order check compares only a WITHOUT ROWID primary key in a full
check. An empty key or a NULL first term skips the comparison.
Proof sketch: Expand the ordering test to expose its guard and row comparison. -/
theorem Table.orderConflict_eq (table : Table) (quick : Bool) (first second : Row) :
    table.orderConflict quick first second =
      let key := UniqueKey.ofColumns table.shape.columns table.shape.primaryKey
      !quick && table.shape.withoutRowid &&
        !(match key.terms with
          | [] => true
          | term :: _ => LiteralData.termValue second term.term == some .null) &&
        entryConflict table.shape.columns key first second := by rfl

/-- An index reports duplicates only in a full check, when the other
entry follows this one and the keys conflict. -/
theorem Table.entryDuplicated_eq (table : Table) (quick : Bool) (index : CheckedIndex)
    (first second : Row) (later : Bool) :
    table.entryDuplicated quick index first second later =
      (table.entryFollows index first second later &&
        (!quick && entryConflict table.shape.columns index.key first second)) := by rfl

end Belay.Sqlite.Model
