module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Mutation.Writes.IntegrityCheckKeyLaws
import Belay.Sqlite.Model.Query.Calm.IntegrityCheckLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Catalog.KeyReadLaws

public section

set_option doc.verso true

/-! Characterize per-row integrity checks by the keys that writes compare. -/

namespace Belay.Sqlite.Model

/-- For every condition, relation and list: the relation holds for every two items of the list
under the condition exactly when, under the condition, it holds for every two items.
Proof sketch: both sides are statements about every sublist of two items. -/
theorem pairwise_imp_iff {α} {condition : Prop} {relation : α → α → Prop} {items : List α} :
    items.Pairwise (fun a b => condition → relation a b) ↔ (condition → items.Pairwise relation) := by
  simp only [List.pairwise_iff_forall_sublist]
  constructor
  · intro all holds a b sub
    exact all sub holds
  · intro all a b sub holds
    exact all holds sub

/-- For every list of choices, relation for each choice and list: every two items are related
for every choice exactly when, for every choice, every two items are related.
Proof sketch: both sides are statements about every sublist of two items, with the quantifiers
swapped. -/
theorem pairwise_forall_iff {α β} {choices : List β} {relation : β → α → α → Prop} {items : List α} :
    items.Pairwise (fun a b => ∀ choice ∈ choices, relation choice a b) ↔
      ∀ choice ∈ choices, items.Pairwise (relation choice) := by
  simp only [List.pairwise_iff_forall_sublist]
  constructor
  · intro all choice member a b sub
    exact all sub choice member
  · intro all a b sub choice member
    exact all choice member sub

/-- For every table, quick flag, two rows of a table with {name}`Table.NotNull` and indexes: the
rows are in order for integrity checking ({name}`Table.orderConflict`) and in every index,
neither entry is followed by an equal entry of the other row ({name}`Table.entryDuplicated`),
exactly when both hold:

* without {lit}`quick`, in a {lit}`WITHOUT ROWID` table with a primary key, their primary keys
  are not equal ({name}`LiteralData.keyEqual`);
* without {lit}`quick`, for every index, their keys on it are not equal.
Proof sketch: the conflicts are the equal keys of the writes ({name}`entryConflict_eq_keyEqual`),
and one of the two entries comes after the other ({name}`Table.entryFollows_total`); a skipped
order check has a NULL first key cell of the second row, so the keys are not equal. -/
theorem Table.conflicts_iff {table : Table} (notNull : table.NotNull) (quick : Bool) (indexes : List CheckedIndex)
    {first second : Row} (firstMember : first ∈ table.rows) (secondMember : second ∈ table.rows) :
    (table.orderConflict quick first second = false ∧ ∀ checked ∈ indexes,
        table.entryDuplicated quick checked first second true = false ∧
          table.entryDuplicated quick checked second first false = false) ↔
      ((quick = false → table.shape.withoutRowid = true → table.shape.primaryKey ≠ [] →
          LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns table.shape.primaryKey) first second = false) ∧
        (quick = false → ∀ checked ∈ indexes, LiteralData.keyEqual checked.key first second = false)) := by
  have clean := notNull.clean firstMember
  have order : table.orderConflict quick first second = false ↔ (quick = false → table.shape.withoutRowid = true →
      table.shape.primaryKey ≠ [] →
      LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns table.shape.primaryKey) first second = false) := by
    rw [Table.orderConflict_eq]
    dsimp only
    rw [entryConflict_eq_keyEqual _ _ _ _ clean]
    cases primary : table.shape.primaryKey with
    | nil => simp [UniqueKey.ofColumns_eq]
    | cons position rest =>
      rw [UniqueKey.ofColumns_eq]
      simp only [List.map_cons, LiteralData.termValue_eq]
      by_cases skipped : second.values[position]? = some .null
      · have unequal : LiteralData.keyEqual
            (UniqueKey.ofColumns table.shape.columns (position :: rest)) first second = false := by
          simp only [LiteralData.keyEqual, UniqueKey.ofColumns_eq, List.map_cons, List.all_cons,
            LiteralData.termValue_eq, skipped]
          cases first.values[position]? <;> simp [LiteralData.keyCellsEqual_iff]
        simp only [UniqueKey.ofColumns_eq, List.map_cons] at unequal
        simp [skipped, unequal]
      · cases quick <;> cases table.shape.withoutRowid <;> simp [skipped]
  have index : ∀ checked ∈ indexes, (table.entryDuplicated quick checked first second true = false ∧
      table.entryDuplicated quick checked second first false = false) ↔
      (quick = false → LiteralData.keyEqual checked.key first second = false) := by
    intro checked _
    rw [Table.entryDuplicated_eq, Table.entryDuplicated_eq]
    rw [entryConflict_eq_keyEqual _ _ _ _ clean, entryConflict_eq_keyEqual _ _ _ _ (notNull.clean secondMember),
      keyEqual_comm _ second first]
    cases quick <;> cases LiteralData.keyEqual checked.key first second <;>
      rcases table.entryFollows_total checked first second with follows | follows <;> simp [follows]
  rw [order]
  exact and_congr_right fun _ => ⟨fun all unquick checked found => (index checked found).mp (all checked found) unquick,
    fun all checked found => (index checked found).mpr fun unquick => all unquick checked found⟩

end Belay.Sqlite.Model
