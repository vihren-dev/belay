module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.RowAgreementLaws
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
import Belay.Sqlite.Model.Catalog.ChildLinkLaws
import Belay.Sqlite.Model.Catalog.ChildMembershipLaws
import Belay.Sqlite.Model.Catalog.CatalogStepLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.MappingCoverageLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.ParentCoverageLaws
import Belay.Sqlite.Model.Resolution.Write.UpdateCoverageLaws

public section

set_option doc.verso true

/-! Agreement on child and parent keys omitted by the UPDATE planner. -/

namespace Belay.Sqlite.Model

/-- For every selected child link omitted by the actual UPDATE filter, unmarked-cell
equality gives child agreement and any self-parent agreement. The self-parent case is
impossible because the filter includes self references. Proof sketch: selected child
positions are declared, and a located self parent makes the self-reference check true. -/
theorem Catalog.updateChildren_unchanged {catalog : Catalog} {link : ForeignKeyLink} {position : Nat}
    {name : Identifier} {table : CatalogTable} {changed : List Nat} {old new : Row}
    (atTarget : catalog[position]? = some { name, entry := .table table })
    (member : link ∈ childLinks catalog.foreignKeyLinks position)
    (inactive : (link.key.childChanged changed || link.key.selfReferences name) = false)
    (coverage : ∀ cell ∉ changed, old.values.getD cell .null = new.values.getD cell .null) :
    link.ChildAgrees old new ∧ ∀ key, link.parent = .located position key → key.RowAgrees old new := by
  obtain ⟨_, selected, _⟩ := (catalog.mem_childLinks_iff position link).mp member
  have inactiveChild : link.key.childChanged changed = false := (Bool.or_eq_false_iff.mp inactive).1
  have inactiveSelf : link.key.selfReferences name = false := (Bool.or_eq_false_iff.mp inactive).2
  refine ⟨ForeignKeyLink.childAgrees_of_unchanged selected inactiveChild coverage, ?_⟩
  intro key located
  have self := Catalog.parentLink_selfReferences atTarget selected located
  rw [inactiveSelf] at self
  contradiction

/-- For every catalog link to a present target, a false parent-change check gives key
agreement when both rows are aliased, aliases belong to the primary key, and unmarked or
absent cells agree. Other parent positions need nothing. Proof sketch: recover the
selected parent key and use {name}`Catalog.parentKey_rowAgrees`. -/
theorem Catalog.updateParents_unchanged {catalog : Catalog} {link : ForeignKeyLink} {position : Nat}
    {table : CatalogTable} {changed : List Nat} {old new : Row}
    (atTarget : catalog.tableAt position = some table)
    (member : link ∈ catalog.foreignKeyLinks)
    (inactive : link.key.parentChanged table changed = false)
    (aliasPrimary : ∀ alias, table.rowidAlias = some alias → alias ∈ table.primaryKey)
    (oldAliased : old.Aliased table.rowidAlias) (newAliased : new.Aliased table.rowidAlias)
    (coverage : ∀ cell, cell ∉ changed ∨ table.columns[cell]? = none →
      old.values.getD cell .null = new.values.getD cell .null) :
    ∀ key, link.parent = .located position key → key.RowAgrees old new := by
  intro key located
  have childMember : link ∈ childLinks catalog.foreignKeyLinks link.child := by
    simp only [childLinks_eq, List.mem_reverse, List.mem_filter, beq_self_eq_true, and_true]
    exact member
  obtain ⟨_, selected, _⟩ := (catalog.mem_childLinks_iff link.child link).mp childMember
  rw [selected] at located
  obtain ⟨parent, found, chosen⟩ := Catalog.parentLink_located located
  obtain ⟨object, atObject, entry, _⟩ := Catalog.findTable_some catalog link.key.table position parent found
  have same : parent = table := by
    cases object with
    | mk name kind =>
      dsimp only at entry
      subst kind
      simpa only [Catalog.tableAt_eq, atObject, Option.some.injEq] using atTarget
  subst parent
  exact Catalog.parentKey_rowAgrees chosen aliasPrimary inactive oldAliased newAliased coverage

/-- For every present target and level-zero UPDATE, aliased rows with equal unmarked
or absent cells agree on every child projection and referencing parent key, when aliases
belong to the primary key. Proof sketch: level zero makes each declaration check false;
the catalog-selection laws give the cells actually read. This discharges the count frame
for UPDATEs that skip both check phases. -/
theorem Catalog.updateLevel_zero_agrees {catalog : Catalog} {position : Nat}
    {name : Identifier} {table : CatalogTable} {changed : List Nat} {old new : Row}
    (atTarget : catalog.tableAt position = some table)
    (zero : updateLevel catalog.foreignKeyLinks position name table changed = 0)
    (aliasPrimary : ∀ alias, table.rowidAlias = some alias → alias ∈ table.primaryKey)
    (oldAliased : old.Aliased table.rowidAlias) (newAliased : new.Aliased table.rowidAlias)
    (coverage : ∀ cell, cell ∉ changed ∨ table.columns[cell]? = none →
      old.values.getD cell .null = new.values.getD cell .null) :
    (∀ link ∈ childLinks catalog.foreignKeyLinks position, link.ChildAgrees old new) ∧
    (∀ link ∈ catalog.foreignKeyLinks, ∀ key,
      link.parent = .located position key → key.RowAgrees old new) := by
  have checks := updateLevel_zero_checks zero
  constructor
  · intro link member
    obtain ⟨_, selected, _⟩ := (catalog.mem_childLinks_iff position link).mp member
    exact ForeignKeyLink.childAgrees_of_unchanged selected (checks.1 link member)
      (fun cell absent => coverage cell (.inl absent))
  · intro link member key selected
    have parentMember : link ∈ parentLinks catalog.foreignKeyLinks position := by
      simp only [parentLinks_eq, List.mem_reverse, List.mem_filter, member, true_and]
      simp [selected]
    exact Catalog.updateParents_unchanged atTarget member (checks.2 link parentMember)
      aliasPrimary oldAliased newAliased coverage key selected

end Belay.Sqlite.Model
