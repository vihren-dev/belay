module

public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Keys
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Catalog.StoredPositionLaws
import Belay.Sqlite.Model.Catalog.CatalogValidLaws
import Belay.Sqlite.Model.Forms.ExprAnyLaws

public section

set_option doc.verso true

/-! An index with nonempty, bounded keys and a bounded filter preserves catalog validity. -/

namespace Belay.Sqlite.Model

open Resolved

/-- For the given width and key term: a column term is at a position below the width, and an
expression term reads below the width. This is what {name}`CatalogIndex.supported` requires of each
term. -/
def KeyTerm.Below (width : Nat) : KeyTerm → Prop
  | .column position => position < width
  | .expression value => value.any (Expr.isColumnFrom width) = false

/-- A column key is in bounds exactly when its position is below the width. -/
theorem KeyTerm.Below.column_iff (width position : Nat) :
    KeyTerm.Below width (.column position) ↔ position < width := by rfl

/-- An expression key is in bounds when it reads no column outside the width. -/
theorem KeyTerm.Below.expression_iff (width : Nat) (value : Resolved.Expr) :
    KeyTerm.Below width (.expression value) ↔ value.any (Expr.isColumnFrom width) = false := by rfl

/-- For every index and width: if
* the index has at least one key;
* the term of every key is below the width ({name}`KeyTerm.Below`);
* the filter of the index, when it has one, reads no column from the width on;

then {name}`CatalogIndex.supported` holds for the index and the width. Proof sketch: the definition
is a conjunction of exactly these facts; the column positions and the expression terms are the
two cases of {name}`KeyTerm.Below`. -/
theorem CatalogIndex.supported_of_below {index : CatalogIndex} {width : Nat}
    (nonempty : index.keys ≠ []) (below : ∀ key ∈ index.keys, key.term.Below width)
    (filter : ∀ resolved, index.filter = some resolved → resolved.any (Expr.isColumnFrom width) = false) :
    index.supported width = true := by
  unfold CatalogIndex.supported
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filterMap, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq]
  refine ⟨⟨⟨nonempty, ?_⟩, ?_⟩, ?_⟩
  · rintro position ⟨key, member, found⟩
    have := below key member
    cases hterm : key.term <;> simp [hterm] at found
    subst found
    simpa [hterm, KeyTerm.Below] using this
  · intro key member
    have := below key member
    cases hterm : key.term <;> simp [hterm, KeyTerm.Below] at this ⊢
    simp [Expr.readsBelow_eq, this]
  · cases present : index.filter with
    | none => rfl
    | some resolved => simp [Expr.readsBelow_eq, filter resolved present]

/-- For every valid catalog, table position, table, name, keys, uniqueness flag and filter: if
* {name}`Catalog.findTable` finds the table at the position;
* the index has any value of the spelling flag ({lit}`exactNames`);
* the name is not reserved;
* the catalog does not find the name;
* the keys are not empty;
* the term of every key is below the number of columns of the table;
* the filter, when there is one, reads no column from that number on;

then the catalog with the index appended ({name}`Catalog.createIndex`) is valid. Proof sketch: the
index is supported under the longer catalog, because the table keeps its position
({name}`Catalog.tableAt_append_of_some`) and {name}`CatalogIndex.supported_of_below` applies;
{name}`Catalog.Valid.append` ends the proof. -/
theorem Catalog.Valid.createIndex {limits : Limits} {catalog : Catalog} {position : Nat}
    {table : CatalogTable} {name tableName : Identifier} {keys : List IndexKey} {unique : Bool}
    {filter : Option Resolved.Expr} {exactNames : Bool} (valid : catalog.Valid limits)
    (found : catalog.findTable tableName = some (position, table)) (notReserved : reservedName name = false)
    (fresh : catalog.find name = none) (nonempty : keys ≠ [])
    (below : ∀ key ∈ keys, key.term.Below table.columns.length)
    (filtered : ∀ resolved, filter = some resolved → resolved.any (Expr.isColumnFrom table.columns.length) = false) :
    (catalog.createIndex name { table := position, keys, unique, filter, exactNames }).Valid limits := by
  refine valid.append _ (fun _ => fresh) ?_
  have present := Catalog.tableAt_append_of_some [{ name, entry := .index { table := position, keys, unique, filter, exactNames } }]
    (Catalog.tableAt_of_findTable found)
  simp only [CatalogObject.supported, notReserved, present, Bool.not_false, Bool.true_and, Option.any_some]
  exact CatalogIndex.supported_of_below nonempty below filtered

end Belay.Sqlite.Model
