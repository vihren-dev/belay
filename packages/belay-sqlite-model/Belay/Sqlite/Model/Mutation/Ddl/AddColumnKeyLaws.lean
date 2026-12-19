module

public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Catalog.AddColumnSearchLaws
import Belay.Sqlite.Model.Query.Calm.RowCheckLaws
import Belay.Sqlite.Model.Expressions.ExprAppendLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every row with at least the width cells, appended cells, and key term that reads only
columns below the width: the term has the same value ({name}`LiteralData.termValue`) on the row
with the cells appended. Proof sketch: a column below the width is a cell of the row, and an
expression is {name}`Resolved.Expr.eval_append`. -/
theorem LiteralData.termValue_append {width : Nat} {row : Row} (wide : width ≤ row.values.length) (extra : List Value)
    {term : KeyTerm} (below : term.readsBelow width = true) :
    termValue (row.appendValues extra) term = termValue row term := by
  cases term with
  | column position =>
    simp only [KeyTerm.readsBelow_eq, decide_eq_true_eq] at below
    simp [termValue_eq, Row.appendValues_eq, List.getElem?_append_left (Nat.lt_of_lt_of_le below wide)]
  | expression value =>
    simp only [KeyTerm.readsBelow_eq] at below
    simp only [termValue_eq, Row.appendValues_eq,
      Resolved.Expr.eval_append _ (Resolved.EvalContext.plain_rowFree 0) row.values extra wide below]

/-- For every two rows with at least the width cells, cells appended to each of them (the same or other
cells), and unique key that reads only columns below the width: the rows with the cells appended conflict
on the key ({name}`LiteralData.keyEqual`) exactly when the rows do. Proof sketch: the filter
({name}`Resolved.Expr.eval_append`) and each term ({name}`LiteralData.termValue_append`) have
the same value on both rows. -/
theorem LiteralData.keyEqual_append {width : Nat} {first second : Row} (firstWide : width ≤ first.values.length)
    (secondWide : width ≤ second.values.length) (firstExtra secondExtra : List Value) {key : UniqueKey}
    (below : key.readsBelow width = true) :
    keyEqual key (first.appendValues firstExtra) (second.appendValues secondExtra) = keyEqual key first second := by
  simp only [UniqueKey.readsBelow_eq, Bool.and_eq_true, List.all_eq_true] at below
  have applies : ∀ (row : Row) (extra : List Value), width ≤ row.values.length →
      keyApplies key (row.appendValues extra) = keyApplies key row := by
    intro row extra wide
    rw [keyApplies_eq, keyApplies_eq]
    cases filter : key.filter with
    | none => rfl
    | some condition =>
      have reads : condition.readsBelow width = true := by simpa [filter] using below.2
      simp only [Row.appendValues_eq, Resolved.Expr.eval_append _ (Resolved.EvalContext.plain_rowFree 0) row.values extra wide reads]
  unfold keyEqual
  rw [applies first firstExtra firstWide, applies second secondExtra secondWide]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  exact forall_congr' fun term => imp_congr_right fun member => by
    rw [termValue_append firstWide firstExtra (below.1 term member),
      termValue_append secondWide secondExtra (below.1 term member)]

/-- For every database, position, column and value: if the database satisfies
{name}`Database.KeysUnique` and meets the condition of ADD COLUMN at the position
({name}`Database.AddColumnCondition`, which requires nothing when the position holds no table),
the database after {name}`Database.addColumn` satisfies
{name}`Database.KeysUnique`. Proof sketch: the keys of every position stay the same
({name}`Catalog.uniqueKeys_addColumn`, {name}`Catalog.uniqueKeys_appendColumn`); the table of
the position gets one cell in each row, which changes no conflict on its keys
({name}`LiteralData.keyEqual_append`), and every other table stays. A position without a table
has no table after ADD COLUMN. -/
theorem Database.KeysUnique.addColumn {database : Database} (unique : database.KeysUnique) {target : Nat}
    (condition : database.AddColumnCondition target) (column : CatalogColumn) (value : Value) :
    (database.addColumn target column value).KeysUnique := by
  apply (Database.EveryTable_iff _ _).mpr
  have keptAt := (Database.EveryTable_iff _ _).mp unique
  intro position table present
  by_cases same : position = target
  · subst same
    cases found : database.table position with
    | none =>
      exfalso
      have absent : database.catalog.tableAt position = none := by simpa [Database.table_eq] using found
      have still := Catalog.tableAt_addColumn_none column absent
      simp [Database.table_eq, Database.addColumn, still] at present
    | some old =>
      rw [Database.table_addColumn column value found, Option.some.injEq] at present
      subst present
      obtain ⟨wide, below⟩ := condition.at_table found
      have keys := Catalog.uniqueKeys_appendColumn database.catalog position old.shape column below
      simp only [Table.appendColumns, List.map_cons, List.map_nil, Database.addColumn, Catalog.uniqueKeys_addColumn, keys]
      intro key member
      rw [List.pairwise_map]
      refine (keptAt position old found key member).imp_of_mem fun {first second} atFirst atSecond distinct => ?_
      rw [LiteralData.keyEqual_append (Nat.le_of_eq (wide.length_eq atFirst).symm) (Nat.le_of_eq (wide.length_eq atSecond).symm)
        _ _ (below key member)]
      exact distinct
  · rw [Database.table_addColumn_other database column value same] at present
    have kept := keptAt position table present
    simp only [Database.addColumn, Catalog.uniqueKeys_addColumn]
    exact kept

end Belay.Sqlite.Model
