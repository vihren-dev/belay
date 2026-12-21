module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.RowAgreementLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.RowAgreementLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import Belay.Sqlite.Model.Resolution.Write.ParentCoverageLaws

public section

set_option doc.verso true

/-! The parent cells preserved when UPDATE skips a foreign key. -/

namespace Belay.Sqlite.Model

/-- For every selected parent key, two aliased rows agree on it when the parent-change
check is false and unmarked or absent cells agree. Each alias must belong to the primary
key. Proof sketch: column keys use their selected cells; rowid keys use the alias cell. -/
theorem Catalog.parentKey_rowAgrees {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {key : ForeignKey} {selected : ParentKey} (found : catalog.parentKey position parent key = some selected)
    (aliasPrimary : ∀ alias, parent.rowidAlias = some alias → alias ∈ parent.primaryKey)
    {changed : List Nat} (unchanged : key.parentChanged parent changed = false)
    {old new : Row} (oldAliased : old.Aliased parent.rowidAlias) (newAliased : new.Aliased parent.rowidAlias)
    (coverage : ∀ cell, cell ∉ changed ∨ parent.columns[cell]? = none →
      old.values.getD cell .null = new.values.getD cell .null) : selected.RowAgrees old new := by
  cases selected with
  | rowid =>
    obtain ⟨alias, aliasAt, absent⟩ := Catalog.parentKey_rowid_unchanged found aliasPrimary unchanged
    rw [Row.Aliased_iff] at oldAliased newAliased
    have same := coverage alias absent.symm
    simp only [List.getD_eq_getElem?_getD, oldAliased alias aliasAt, newAliased alias aliasAt,
      Option.getD_some, Value.integer.injEq] at same
    exact same
  | columns pairs =>
    intro pair member
    exact coverage pair.2 (Catalog.parentKey_columns_unchanged found member unchanged).symm

end Belay.Sqlite.Model
