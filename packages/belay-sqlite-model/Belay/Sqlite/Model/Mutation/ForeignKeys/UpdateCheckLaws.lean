module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ParentRowLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.RowCoverageLaws
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.MutationBoundLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineInvariantLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import Belay.Sqlite.Model.Resolution.Write.AssignmentLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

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

/-- For a good input and checked replacement of an existing row, actual old/new
check results bound the replacement's violation count by the final counter. Catalog
comparison facts and cell/rowid coverage justify omitted checks. If SQLite retains a stale
row for a low-level update, each processed parent link must have another child table.
Proof sketch: use the exact frame at level zero; otherwise apply the replacement bound,
with assignment coverage for omitted checks and agreement for retained stale child rows. -/
theorem updateChecks_covered_bound {profile : Profile} {catalog : Catalog} {state before checked : KeyState}
    {position : Nat} {name : Identifier} {shape : CatalogTable} {table : Table}
    (good : KeyState.ForeignKeyInvariant profile catalog state) (facts : catalog.ForeignKeyComparisons)
    (object : catalog[position]? = some {name, entry := .table shape})
    (present : (state.database catalog).table position = some table)
    (change : Row → Row) (changed : List Nat) (covers : RowChange.Covers shape changed change)
    (old : Row) (member : old ∈ table.rows)
    (passed : checkedUpdate catalog state position old (change old) = .ok ())
    (noStaleScan : (updateLevel catalog.foreignKeyLinks position name shape changed ≤ 1 ∧
      (shape.rowidAlias.any changed.contains || (shape.withoutRowid && shape.primaryKey.any changed.contains)) = false) →
      ∀ link ∈ (parentLinks catalog.foreignKeyLinks position).filter (·.key.parentChanged shape changed), link.child ≠ position)
    (oldResult : (if updateLevel catalog.foreignKeyLinks position name shape changed != 0 then
      oldSteps catalog state position old
        ((childLinks catalog.foreignKeyLinks position).filter fun link => link.key.childChanged changed || link.key.selfReferences name)
        ((parentLinks catalog.foreignKeyLinks position).filter (·.key.parentChanged shape changed)) false else pure state) = .ok before)
    (newResult : (if updateLevel catalog.foreignKeyLinks position name shape changed != 0 then
      newSteps catalog (before.changeRows position (fun rows => rows.filter (·.rowid != old.rowid))) position (change old)
        ((childLinks catalog.foreignKeyLinks position).filter fun link => link.key.childChanged changed || link.key.selfReferences name)
        ((parentLinks catalog.foreignKeyLinks position).filter (·.key.parentChanged shape changed)) true
        (if updateLevel catalog.foreignKeyLinks position name shape changed ≤ 1 &&
          !(shape.rowidAlias.any changed.contains || (shape.withoutRowid && shape.primaryKey.any changed.contains)) then some old else none)
        changed else pure (before.changeRows position (fun rows => rows.filter (·.rowid != old.rowid)))) = .ok checked) :
    (((state.database catalog).setRows position (LiteralData.replaceRow table old (change old)).rows).foreignKeyViolations : Int) ≤
      checked.counter := by
  have atShape : catalog.tableAt position = some shape := by simp only [Catalog.tableAt_eq, object]
  have sameShape : table.shape = shape := by
    have other := KeyState.table_shape present
    rw [atShape, Option.some.injEq] at other
    exact other.symm
  obtain ⟨constraints, admitted⟩ := checkedUpdate_ok passed present
  have oldWide : old.values.length = shape.columns.length := by
    rw [← sameShape]
    have wide := (Database.EveryTable_iff _ _).mp ((Database.RowsWide_iff _).mp good.admitted.rowsWide) position table present
    exact Table.RowsWide.length_eq wide member
  have oldAliased : old.Aliased shape.rowidAlias := by
    rw [← sameShape]
    have aliased := (Database.EveryTable_iff _ _).mp ((Database.RowsAliased_iff _).mp good.admitted.rowsAliased) position table present
    exact (Table.RowsAliased_iff_forall _).mp aliased old member
  have newFacts := (LiteralData.rowAdmitted_iff _ _).mp admitted
  rw [sameShape] at newFacts
  have aliasPrimary := fun alias (found : shape.rowidAlias = some alias) =>
    CatalogTable.alias_primaryKey (good.admitted.catalogSupported.tableSupported atShape) found
  have coverage := covers.cells old oldWide oldAliased
  by_cases zero : updateLevel catalog.foreignKeyLinks position name shape changed = 0
  · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at oldResult newResult
    subst before
    subst checked
    have unchanged := Catalog.updateLevel_zero_agrees atShape zero aliasPrimary oldAliased newFacts.2.2.2 coverage
    have count := Database.foreignKeyViolations_replace_unchanged present
      (KeyState.table_aligned good.admitted.rowsShaped present) ((Database.EveryTable_iff _ _).mp ((Database.RowidsDistinct_iff _).mp good.admitted.rowidsDistinct) position table present)
      old (change old) member unchanged.1 unchanged.2
    rw [count]
    exact good.2
  · simp only [bne_iff_ne] at oldResult newResult
    rw [ite_eq_left zero] at oldResult newResult
    apply updateChecks_replace_bound good.2 present
      (KeyState.table_aligned good.admitted.rowsShaped present) ((Database.EveryTable_iff _ _).mp ((Database.RowidsDistinct_iff _).mp good.admitted.rowidsDistinct) position table present)
      good.admitted.rowsStored old (change old) member (by simpa only [sameShape] using newFacts.2.2.1)
      (keysUniqueFacts.constraints _ _ _ constraints) (passed_rowidsDistinct constraints)
      (fun link inside key child located childAt => facts.scans link inside position key child.shape table.shape
        located (KeyState.table_shape childAt) (KeyState.table_shape present))
      (fun link inside pairs located => facts.unique link inside position pairs table.shape located (KeyState.table_shape present))
      (fun link => link.key.childChanged changed || link.key.selfReferences name)
      (fun link => link.key.parentChanged shape changed)
      (fun link inside ignored => Catalog.updateChildren_unchanged object inside ignored (fun cell outside => coverage cell (.inl outside)))
      (fun link inside ignored => Catalog.updateParents_unchanged atShape inside ignored aliasPrimary oldAliased newFacts.2.2.2 coverage)
      (if updateLevel catalog.foreignKeyLinks position name shape changed ≤ 1 &&
        !(shape.rowidAlias.any changed.contains || (shape.withoutRowid && shape.primaryKey.any changed.contains)) then some old else none)
      changed ?_ ?_ ?_ oldResult newResult
    · intro link inside key located
      have selected := List.mem_filter.mp inside |>.1
      obtain ⟨inLinks, childAt⟩ := (mem_childLinks_iff _ _ _).mp selected
      simpa only [sameShape] using facts.self link inLinks key shape (by simpa only [childAt] using located) (by simpa only [childAt] using atShape)
    · intro link _ key _ previous member
      split at member
      · rename_i retained
        have notMoved : (shape.rowidAlias.any changed.contains ||
            (shape.withoutRowid && shape.primaryKey.any changed.contains)) = false := by
          simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp retained).2
        have unmoved : shape.rowidAlias.any changed.contains = false := (Bool.or_eq_false_iff.mp notMoved).1
        apply staleRows_agree key old (change old) changed
          (covers.rowid old oldWide oldAliased unmoved).symm (fun cell outside => coverage cell (.inl outside)) previous member
      · cases key <;> simp [staleRows] at member
    · split
      · rename_i retained
        right
        apply noStaleScan
        exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp retained).1, by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp retained).2⟩
      · exact .inl rfl

end Belay.Sqlite.Model

end
