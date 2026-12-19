module

public import Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfied
import Belay.Sqlite.Model.Catalog.ForeignKeyMappingLaws

import all Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfied
import all Belay.Sqlite.Model.Query.Calm.ParentLookup
public import Belay.Sqlite.Model.Query.Calm.ParentLookup
import Belay.Sqlite.Model.Catalog.MappingCoverageLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every database, link and row, if the link uses that catalog's selection, substituting
its selected mapping leaves satisfaction unchanged. Proof sketch: identify the replaced field. -/
theorem ForeignKeyMapping.selected_satisfied (database : Database) (link : ForeignKeyLink) (row : Row)
    (selected : link.parent = database.catalog.parentLink link.key) :
    (database.catalog.foreignKeyMapping.link link.child link.key).satisfied database row =
      link.satisfied database row := by
  cases link
  simp only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent] at *
  subst selected
  rfl

/-- For every catalog-selected link and values, a NULL found by its selected child
projection also occurs among the declared child columns. This includes repeated parent
columns. Proof sketch: each selected position belongs to the declared child columns. -/
theorem ForeignKeyLink.hasNull_declared {catalog : Catalog} {link : ForeignKeyLink} {values : List Value}
    (selected : link.parent = catalog.parentLink link.key) (nullable : link.hasNull values = true) :
    link.key.columns.any (fun position => values.getD position .null == .null) = true := by
  cases choice : link.parent with
  | missing | mismatch => simpa only [ForeignKeyLink.hasNull, choice] using nullable
  | located parent key =>
    simp only [ForeignKeyLink.hasNull, choice, childValues, List.any_map, Function.comp_def, List.any_eq_true] at nullable
    obtain ⟨position, member, empty⟩ := nullable
    exact List.any_eq_true.mpr ⟨position, Catalog.parentLink_child_mem selected choice member, empty⟩

/-- For every link located at an empty parent and every satisfying child row, the selected
child projection contains NULL. The parent definition may be absent. Proof sketch: an
empty parent provides no matching row, so only the NULL branch can satisfy the link. -/
theorem ForeignKeyLink.hasNull_of_empty_parent {database : Database} {link : ForeignKeyLink} {row : Row}
    {parent : Nat} {key : ParentKey} (located : link.parent = .located parent key)
    (empty : database.rowsAt parent = []) (holds : link.satisfied database row = true) :
    link.hasNull row.values = true := by
  simp only [ForeignKeyLink.satisfied, located, empty] at holds
  cases found : database.catalog.tableAt parent with
  | none => simpa only [found, Bool.or_false] using holds
  | some shape =>
    simp only [found] at holds
    cases key with
    | columns pairs => simpa only [parentFound, Option.any_none, List.any_nil, Bool.or_false] using holds
    | rowid =>
      simp only [parentFound] at holds
      split at holds <;> simpa only [Option.any_none, List.any_nil, Bool.or_false] using holds

/-- For a selected link at an empty parent, every satisfying row has a declared NULL key.
Thus any next mapping with no located comparison accepts that row by its declaration fallback.
Proof sketch: emptiness forces a selected NULL; selected positions are declared positions. -/
theorem ForeignKeyLink.hasNull_unresolved_of_empty_parent {database : Database} {link next : ForeignKeyLink}
    {row : Row} {parent : Nat} {comparison : ParentKey}
    (selected : link.parent = database.catalog.parentLink link.key)
    (located : link.parent = .located parent comparison) (empty : database.rowsAt parent = [])
    (holds : link.satisfied database row = true) (sameKey : next.key = link.key)
    (unresolved : ∀ position key, next.parent ≠ .located position key) : next.hasNull row.values = true := by
  have nullable := ForeignKeyLink.hasNull_declared selected (ForeignKeyLink.hasNull_of_empty_parent located empty holds)
  cases choice : next.parent with
  | missing | mismatch => simpa only [ForeignKeyLink.hasNull, choice, sameKey] using nullable
  | located position key => exact (unresolved position key choice).elim

end Belay.Sqlite.Model
