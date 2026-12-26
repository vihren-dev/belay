module

public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
public import Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Resolution.Ddl.KeyLaws
import Belay.Sqlite.Model.Resolution.Ddl.TableConstraintLaws
import Belay.Sqlite.Model.Resolution.Ddl.TableFinishLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Ddl.TableConstraintLaws
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws
import all Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

/-! The column definitions of CREATE TABLE keep the invariant of the table (ADR 0022, D3, slice 4):
each definition adds one column and applies its constraints, so a draft stays a draft, the number of
columns stays within the limit, and the names are the names of the definitions. -/

namespace Belay.Sqlite.Model

/-- For every draft table, definition and name that is not the name of a column of the table: the
table with the defined column added is building the column. Proof sketch: the new column has a name
that no other column has, the keys and the alias columns keep their positions, and a strict ANY
column has the declared type ANY because the strict type is read from that type. -/
theorem CatalogTable.Building.defined {table : CatalogTable} (draft : table.Draft)
    (definition : Syntax.ColumnDefinition) (fresh : (columnPosition table.columns definition.name).isNone = true) :
    ({ table with columns := table.columns ++ [definedColumn table.strict definition] } : CatalogTable).Building
      definition := by
  obtain ⟨shaped, ordinary, declared⟩ := draft
  have absent := columnPosition_absent fresh
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ordinary, ?_⟩, by simp [definedColumn]⟩
  · intro position member
    have := shaped.primaryKey position member
    simp only [List.length_append, List.length_singleton]; omega
  · intro key member
    obtain ⟨nonempty, below⟩ := shaped.uniqueKeys key member
    exact ⟨nonempty, fun position inside => by
      have := below position inside
      simp only [List.length_append, List.length_singleton]; omega⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.not_mem_nil]
    refine ⟨shaped.names, by simp, ?_⟩
    intro name inOld other inNew
    simp only [List.mem_singleton] at inNew
    subst inNew
    obtain ⟨column, inColumns, rfl⟩ := List.mem_map.mp inOld
    have := absent column inColumns
    simp only [Identifier.sameName_eq, beq_eq_false_iff_ne, ne_eq] at this
    simpa [definedColumn] using this
  · intro position found
    obtain ⟨key, column, at_position, rest⟩ := shaped.alias position found
    refine ⟨key, column, ?_, rest⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_position).1).trans at_position
  · intro column member strict
    rcases List.mem_append.mp member with old | new
    · exact declared column old strict
    · simp only [List.mem_singleton] at new
      subst new
      simp only [definedColumn] at strict ⊢
      split at strict
      · exact eq_any_of_ofReported strict
      · cases strict

/-- For every limit, table name, draft table that has at most as many columns as the limit and list of
definitions: if {name}`addDefinitions` gives a table, the table is a draft with at most as many columns
as the limit, the names of the columns of the table followed by the names of the definitions, and the
strictness of the table. Proof sketch: induction over the definitions; one definition adds a column
({name}`CatalogTable.Building.defined`), its constraints keep the building
({name}`applyConstraint_step`, by {name}`foldlM_except_invariant`), and the check of the limit keeps
the number of columns within it. -/
theorem addDefinitions_draft {limit : Nat} {tableName : Identifier} :
    ∀ {definitions : List Syntax.ColumnDefinition} {table result : CatalogTable}, table.Draft →
      table.columns.length ≤ limit → addDefinitions limit tableName table definitions = .ok result →
      result.Draft ∧ result.columns.length ≤ limit ∧
        result.columns.map (·.name) = table.columns.map (·.name) ++ definitions.map (·.name) ∧
        result.strict = table.strict
  | [], table, result, draft, within, ok => by
    cases ok
    exact ⟨draft, within, by simp, rfl⟩
  | definition :: rest, table, result, draft, within, ok => by
    unfold addDefinitions at ok
    split at ok
    all_goals split at ok
    all_goals first | (cases ok; done) | skip
    rename_i fresh fits
    simp only [exceptBind_eq_ok] at ok
    obtain ⟨constrained, folded, next⟩ := ok
    have building := CatalogTable.Building.defined draft definition (by simpa using fresh)
    generalize hadded : ({ table with columns := table.columns ++ [definedColumn table.strict definition] } :
      CatalogTable) = added at folded building
    have kept := foldlM_except_invariant (applyConstraint tableName definition)
      (fun table => table.Building definition ∧ table.columns.map (·.name) = added.columns.map (·.name) ∧
        table.strict = added.strict)
      (fun _ _ _ before step => by
        have next := applyConstraint_step before.1 _ step
        exact ⟨next.1, next.2.1.trans before.2.1, next.2.2.trans before.2.2⟩)
      definition.constraints added constrained ⟨building, rfl, rfl⟩ folded
    obtain ⟨builds, names, strict⟩ := kept
    have length : constrained.columns.length = table.columns.length + 1 := by
      have := congrArg List.length names
      subst hadded
      simpa using this
    obtain ⟨draft', within', names', strict'⟩ := addDefinitions_draft builds.1 (by omega) next
    refine ⟨draft', within', ?_, strict'.trans (strict.trans (by subst hadded; rfl))⟩
    rw [names', names]
    subst hadded
    simp [definedColumn]

/-! CREATE TABLE gives a valid catalog (ADR 0022, D3, slice 4): when the resolver of a script
appends a table to a valid catalog, the catalog stays valid. The proof follows the stages of
{lit}`resolveCreateTable`: the definitions and the table constraints give a draft
({lit}`ColumnDefinitionShapeLaws`, {lit}`TableConstraintShapeLaws`), the options of the table keep
its shape, and the CHECK constraints and the generated columns end it ({lit}`FinishedTableLaws`). -/

/-- For every strictness, the table without columns, keys and rowid alias is a draft. Proof sketch: every clause of {name}`CatalogTable.Draft` is about the members of an empty list, or about the rowid alias, which is none.  -/
theorem CatalogTable.draft_empty (strict : Bool) : ({ columns := [], strict } : CatalogTable).Draft :=
  ⟨⟨by simp, by simp, by simp, fun _ found => by cases found⟩, rfl, by simp [AnyDeclared]⟩

/-- For every limits, name, definitions, table constraints and strictness: if the definitions and then the
table constraints give a table, the table is a draft that has the names of the definitions and at most
as many columns as the limit. Proof sketch: {name}`addDefinitions_draft` and
{name}`addTableConstraints_draft` from the table without columns. -/
theorem CatalogTable.draft_of_built {limit : Nat} {name : Identifier} {strict : Bool}
    {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint} {table : CatalogTable}
    (built : (addDefinitions limit name { columns := [], strict } definitions >>=
      (addTableConstraints name · constraints)) = .ok table) :
    table.Draft ∧ table.columns.map (·.name) = definitions.map (·.name) ∧ table.columns.length ≤ limit := by
  obtain ⟨defined, hdefined, hconstraints⟩ := exceptBind_eq_ok.mp built
  obtain ⟨draft, within, names, _⟩ := addDefinitions_draft (CatalogTable.draft_empty strict) (by simp) hdefined
  obtain ⟨final, finalNames⟩ := addTableConstraints_draft draft hconstraints
  refine ⟨final, ?_, ?_⟩
  · rw [finalNames, names]; simp
  · have := congrArg List.length finalNames
    simp only [List.length_map] at this
    omega

/-- For every limits, definitions, table constraints and table: the spelling of the names
({name}`CatalogTable.withSpelling`) does not change whether the table is supported. Proof sketch: the
spelling sets only fields that {name}`CatalogTable.supported` does not read, so both sides are one term. -/
theorem CatalogTable.supported_withSpelling (limits : Limits) (definitions : List Syntax.ColumnDefinition)
    (constraints : List Syntax.TableConstraint) (table : CatalogTable) :
    (table.withSpelling definitions constraints).supported limits = table.supported limits := by
  unfold withSpelling
  exact supported_spelling _ _ _ _

/-- For every valid catalog and every table that CREATE TABLE builds: if the name is not used, is not
reserved, the table is supported, and its allocation flag is valid with room for its sequence table,
the catalog with the table and any new sequence table appended is valid. The appended table is the
table with the spelling of its definitions and constraints ({name}`CatalogTable.withSpelling`), which does not
change whether it is supported. The stages before
the table are facts about the table {lit}`first`, which the options of the table give, and the CHECK
constraints and generated columns that follow. Proof sketch: {name}`Catalog.Valid.appendTable`, with the
table supported by {name}`CatalogTable.supported_of_finished`. -/
theorem Catalog.Valid.createTable {context : ResolveContext} {catalog : Catalog} {name : Identifier}
    {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {first second third : CatalogTable} (valid : catalog.Valid context.profile.limits)
    (execution : context.mode = .execution) (fresh : catalog.find name = none)
    (notReserved : ¬(reservedName name &&
      !(context.mode == Mode.description && statisticsTable name definitions constraints)) = true)
    (shaped : first.Shaped) (aliasKind : first.rowidAlias.isSome = true → first.withoutRowid = false)
    (named : first.columns.map (·.name) = definitions.map (·.name))
    (within : first.columns.length ≤ context.profile.limits.columns)
    (notGenerated : ¬(first.columns.all fun column => column.generated.isSome) = true)
    (ordinaryNames : (definitions.any fun definition => rowidName definition.name) = false)
    (checked : resolveTableChecks context.profile.dqsDdl (Scope.single name first.columns !first.withoutRowid)
      first definitions constraints = .ok second)
    {scope : Scope} (generated : resolveGeneratedColumns context.profile.dqsDdl scope second
      definitions = .ok third)
    (alias : ¬(!third.autoKeySupported) = true)
    (room : ¬(third.autoIncrement && !Catalog.sequenceTable.supported context.profile.limits) = true) :
    (catalog.createTableWithSequence name (third.withSpelling definitions constraints)).Valid context.profile.limits := by
  have ordinary : reservedName name = false := by simpa [execution] using notReserved
  have auto : third.autoKeySupported = true := by simpa using alias
  have supported := (CatalogTable.supported_withSpelling _ definitions constraints _).trans <|
    CatalogTable.supported_of_finished shaped aliasKind named within notGenerated ordinaryNames checked generated
  refine valid.appendTableWithSequence fresh ordinary supported ?_ room
  unfold CatalogTable.withSpelling
  exact (CatalogTable.autoKeySupported_spelling ..).trans auto

/-- For every context in execution mode, valid catalog, name, definitions and table constraints: if
* the name is not found in the catalog and is not reserved;
* the definitions and then the table constraints give a table ({lit}`table`);
* not every column of {name}`CatalogTable.asWithoutRowid` of the table is generated;
* the CHECK constraints resolve for that table to {lit}`second`, and the generated columns of
  {lit}`second` resolve to {lit}`third`;
* no definition has the name of the rowid;
* the allocation flag is valid, and AUTOINCREMENT has room for a two-column table;

then the catalog with {lit}`third` and its spelling ({name}`CatalogTable.withSpelling`) and any new sequence table appended ({name}`Catalog.createTableWithSequence`) is valid. Proof sketch: the
table is a draft ({name}`CatalogTable.draft_of_built`), its WITHOUT ROWID form is shaped
({name}`CatalogTable.asWithoutRowid_shaped`), and {name}`Catalog.Valid.createTable` ends the proof. -/
theorem Catalog.Valid.createTable_withoutRowid {context : ResolveContext} {catalog : Catalog} {name : Identifier}
    {strict : Bool} {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {table second third : CatalogTable} (valid : catalog.Valid context.profile.limits)
    (execution : context.mode = .execution) (fresh : catalog.find name = none)
    (notReserved : ¬(reservedName name &&
      !(context.mode == Mode.description && statisticsTable name definitions constraints)) = true)
    (built : (addDefinitions context.profile.limits.columns name { columns := [], strict } definitions >>=
      (addTableConstraints name · constraints)) = .ok table)
    (notGenerated : ¬(table.asWithoutRowid.columns.all fun column => column.generated.isSome) = true)
    (checked : resolveTableChecks context.profile.dqsDdl
      (Scope.single name table.asWithoutRowid.columns !table.asWithoutRowid.withoutRowid) table.asWithoutRowid
      definitions constraints = .ok second)
    {scope : Scope} (generated : resolveGeneratedColumns context.profile.dqsDdl scope second
      definitions = .ok third)
    (ordinaryNames : ¬(definitions.any fun definition => rowidName definition.name) = true)
    (alias : ¬(!third.autoKeySupported) = true)
    (room : ¬(third.autoIncrement && !Catalog.sequenceTable.supported context.profile.limits) = true) :
    (catalog.createTableWithSequence name (third.withSpelling definitions constraints)).Valid context.profile.limits := by
  obtain ⟨draft, named, within⟩ := CatalogTable.draft_of_built built
  have layouts := table.asWithoutRowid_layouts
  refine Valid.createTable valid execution fresh notReserved (CatalogTable.asWithoutRowid_shaped draft)
    (fun some => by simp [CatalogTable.asWithoutRowid] at some) ((names_eq_of_layout layouts).trans named)
    (by have := congrArg List.length layouts; simp only [List.length_map] at this; omega) notGenerated
    (by simpa using ordinaryNames)
    checked generated alias room

/-- For every context in execution mode, valid catalog, name, definitions and table constraints: if
* the name is not found in the catalog and is not reserved;
* the definitions and then the table constraints give a table ({lit}`table`);
* not every column of {name}`CatalogTable.withStrictKeys` of the table is generated;
* the CHECK constraints resolve for that table to {lit}`second`, and the generated columns of
  {lit}`second` resolve to {lit}`third`;
* no definition has the name of the rowid;
* the allocation flag is valid, and AUTOINCREMENT has room for a two-column table;

then the catalog with {lit}`third` and its spelling ({name}`CatalogTable.withSpelling`) and any new sequence table appended ({name}`Catalog.createTableWithSequence`) is valid. Proof sketch: the
table is a draft ({name}`CatalogTable.draft_of_built`), its form with strict keys is shaped
({name}`CatalogTable.withStrictKeys_shaped`), and {name}`Catalog.Valid.createTable` ends the proof. -/
theorem Catalog.Valid.createTable_ordinary {context : ResolveContext} {catalog : Catalog} {name : Identifier}
    {strict : Bool} {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {table second third : CatalogTable} (valid : catalog.Valid context.profile.limits)
    (execution : context.mode = .execution) (fresh : catalog.find name = none)
    (notReserved : ¬(reservedName name &&
      !(context.mode == Mode.description && statisticsTable name definitions constraints)) = true)
    (built : (addDefinitions context.profile.limits.columns name { columns := [], strict } definitions >>=
      (addTableConstraints name · constraints)) = .ok table)
    (notGenerated : ¬(table.withStrictKeys.columns.all fun column => column.generated.isSome) = true)
    (checked : resolveTableChecks context.profile.dqsDdl
      (Scope.single name table.withStrictKeys.columns !table.withStrictKeys.withoutRowid) table.withStrictKeys
      definitions constraints = .ok second)
    {scope : Scope} (generated : resolveGeneratedColumns context.profile.dqsDdl scope second
      definitions = .ok third)
    (ordinaryNames : ¬(definitions.any fun definition => rowidName definition.name) = true)
    (alias : ¬(!third.autoKeySupported) = true)
    (room : ¬(third.autoIncrement && !Catalog.sequenceTable.supported context.profile.limits) = true) :
    (catalog.createTableWithSequence name (third.withSpelling definitions constraints)).Valid context.profile.limits := by
  obtain ⟨draft, named, within⟩ := CatalogTable.draft_of_built built
  have layouts := table.withStrictKeys_layouts
  obtain ⟨shaped, ordinary, _⟩ := CatalogTable.withStrictKeys_shaped draft
  refine Valid.createTable valid execution fresh notReserved shaped (fun _ => ordinary.trans draft.ordinary)
    ((names_eq_of_layout layouts).trans named)
    (by have := congrArg List.length layouts; simp only [List.length_map] at this; omega) notGenerated
    (by simpa using ordinaryNames) checked generated alias room

/-- For every context in execution mode, valid catalog and successful resolution of CREATE TABLE, the
catalog after the resolution is valid. Proof sketch: split every branch of the resolver; a prepare error
returns the catalog, and the branch that appends a table is the one of
{name}`Catalog.Valid.createTable_withoutRowid` and {name}`Catalog.Valid.createTable_ordinary`. -/
theorem resolveCreateTable_valid (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    (valid : catalog.Valid context.profile.limits) (execution : context.mode = .execution)
    {owner : Identifier}
    (ok : resolveCreateTable context catalog name columns constraints options owner = .ok (statement, after)) :
    after.Valid context.profile.limits := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (exact absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)) (by simp [CatalogObject.isTrigger_eq]))
    | (cases ok; done)
    | (cases ok; exact Catalog.Valid.createTable_withoutRowid valid execution (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
    | (cases ok; exact Catalog.Valid.createTable_ordinary valid execution (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))

end Belay.Sqlite.Model
