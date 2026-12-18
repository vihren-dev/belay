module

public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
public import Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Ddl.BoundsLaws
import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.TableShapeLaws

public section

set_option doc.verso true

/-! The last steps of CREATE TABLE keep the invariant of the table (ADR 0022, D3, slice 4): the
resolution of the CHECK constraints ({lit}`resolveTableChecks`) and of the generated columns
({lit}`resolveGeneratedColumns`) change the CHECK constraints and the generated expressions, but not
the layouts of the columns, the keys, the alias or the rowid kind. -/

namespace Belay.Sqlite.Model

/-- For every columns and definitions that are equally many, and every function on the columns, the values of the function on the first columns of the numbered pairs of columns and definitions are the values of the function on the columns. Proof sketch: dropping the numbers and the definitions of the pairs leaves the columns ({name}`List.map_fst_zip`).  -/
theorem map_zipped_columns {α : Type} (columns : List CatalogColumn) (definitions : List Syntax.ColumnDefinition)
    (equal : columns.length = definitions.length) (value : CatalogColumn → α) :
    ((columns.zip definitions).zipIdx.map fun item => value item.1.1) = columns.map value := by
  have first : (columns.zip definitions).zipIdx.map (fun item => value item.1.1) =
      ((columns.zip definitions).zipIdx.map Prod.fst).map (fun pair => value pair.1) := by
    rw [List.map_map]; rfl
  have second : (columns.zip definitions).map (fun pair => value pair.1) =
      ((columns.zip definitions).map Prod.fst).map value := by
    rw [List.map_map]; rfl
  rw [first, List.zipIdx_map_fst, second, List.map_fst_zip (by omega)]

/-- For every table with as many columns as definitions: if {name}`resolveTableChecks` gives a table,
the table has the layouts of the columns, the primary key, the UNIQUE keys, the rowid alias and the rowid
kind of the table. Proof sketch: the columns are the checked columns, which have the layouts of the columns
({name}`mapM_ok_map_eq`); no column is left to append, because there are as many columns as
definitions. -/
theorem resolveTableChecks_keeps {dqs : Bool} {scope : Scope} {table result : CatalogTable}
    {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    (equal : table.columns.length = definitions.length)
    (ok : resolveTableChecks dqs scope table definitions constraints = .ok result) :
    result.columns.map CatalogColumn.layout = table.columns.map CatalogColumn.layout ∧
      result.primaryKey = table.primaryKey ∧ result.uniqueKeys = table.uniqueKeys ∧
      result.rowidAlias = table.rowidAlias ∧ result.withoutRowid = table.withoutRowid := by
  simp only [resolveTableChecks, exceptBind_eq_ok] at ok
  obtain ⟨checked, hc, _, _, same⟩ := ok
  cases same
  have layouts := mapM_ok_map_eq _ CatalogColumn.layout (fun item => item.1.1.layout) (fun item result hf => by
    simp only [exceptFmap_eq_ok, exceptMapError_eq_ok] at hf
    obtain ⟨_, _, rfl⟩ := hf
    rfl) hc
  rw [List.drop_of_length_le (by omega)] at *
  exact ⟨by simpa [map_zipped_columns _ _ equal] using layouts, rfl, rfl, rfl, rfl⟩

/-- For every table with as many columns as definitions: if {name}`resolveGeneratedColumns` gives a
table, the table has the layouts and the CHECK constraints of the columns, the CHECK constraints, the
keys, the alias and the rowid kind of the table. Proof sketch: a column changes only the expression of
a generated column, which keeps the generated flag and the checks ({name}`mapM_ok_map_eq`); no column is
left to append. -/
theorem resolveGeneratedColumns_keeps {dqs : Bool} {scope : Scope} {table result : CatalogTable}
    {definitions : List Syntax.ColumnDefinition}
    (equal : table.columns.length = definitions.length)
    (ok : resolveGeneratedColumns dqs scope table definitions = .ok result) :
    result.columns.map CatalogColumn.layout = table.columns.map CatalogColumn.layout ∧
      result.columns.map (·.checks) = table.columns.map (·.checks) ∧ result.checks = table.checks ∧
      result.primaryKey = table.primaryKey ∧ result.uniqueKeys = table.uniqueKeys ∧
      result.rowidAlias = table.rowidAlias ∧ result.withoutRowid = table.withoutRowid := by
  simp only [resolveGeneratedColumns, exceptBind_eq_ok] at ok
  obtain ⟨columns, hc, rest⟩ := ok
  have pairs := mapM_ok_map_eq _ (fun column => (column.layout, column.checks))
    (fun item => (item.1.1.layout, item.1.1.checks)) (fun item result hf => by
      cases hg : item.1.1.generated with
      | none => cases hd : item.1.2.generatedExpression <;> (simp only [hg, hd] at hf; cases hf; rfl)
      | some how =>
        cases hd : item.1.2.generatedExpression with
        | none => simp only [hg, hd] at hf; cases hf; rfl
        | some pair =>
          obtain ⟨item', expression⟩ := pair
          simp only [hg, hd, exceptFmap_eq_ok, exceptMapError_eq_ok] at hf
          obtain ⟨_, _, rfl⟩ := hf
          simp [CatalogColumn.layout, hg]) hc
  rw [map_zipped_columns _ _ equal (fun column => (column.layout, column.checks))] at pairs
  have columnsEq : columns ++ table.columns.drop definitions.length = columns := by
    rw [List.drop_of_length_le (by omega)]; simp
  split at rest
  · cases rest
    simp only [columnsEq, and_true]
    refine ⟨?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) pairs
    · simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) pairs
  · cases rest

/-! The table that CREATE TABLE builds is supported (ADR 0022, D3, slice 4): the facts of
{lit}`CatalogTable.SupportedFacts` hold for the table after the options of the table, the CHECK
constraints and the generated columns. -/

/-- For every table, {name}`CatalogTable.asWithoutRowid` of the table has the layouts of the columns of
the table. Proof sketch: it changes only the NOT NULL flag of columns. -/
theorem CatalogTable.asWithoutRowid_layouts (table : CatalogTable) :
    table.asWithoutRowid.columns.map CatalogColumn.layout = table.columns.map CatalogColumn.layout :=
  map_mapIdx _ _ _ fun position column => by split <;> rfl

/-- For every table, {name}`CatalogTable.withStrictKeys` of the table has the layouts of the columns of
the table. Proof sketch: it changes only the NOT NULL flag of columns. -/
theorem CatalogTable.withStrictKeys_layouts (table : CatalogTable) :
    table.withStrictKeys.columns.map CatalogColumn.layout = table.columns.map CatalogColumn.layout := by
  unfold CatalogTable.withStrictKeys
  split
  · rfl
  · exact map_mapIdx _ _ _ fun position column => by split <;> rfl

/-- For every draft table, {name}`CatalogTable.asWithoutRowid` of the table satisfies
{name}`CatalogTable.Shaped`. Proof sketch: the layouts of the columns stay, the primary key loses
its repeated positions, and the rowid alias is none. -/
theorem CatalogTable.asWithoutRowid_shaped {table : CatalogTable} (draft : table.Draft) :
    table.asWithoutRowid.Shaped := by
  have layouts := table.asWithoutRowid_layouts
  have length : table.asWithoutRowid.columns.length = table.columns.length := by
    simpa using congrArg List.length layouts
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro position member
    rw [length]
    exact draft.shaped.primaryKey position (List.mem_eraseDups.mp member)
  · rw [length]; exact draft.shaped.uniqueKeys
  · rw [folded_eq_of_names (names_eq_of_layout layouts)]; exact draft.shaped.names
  · intro position found; cases found

/-- For every draft table, {name}`CatalogTable.withStrictKeys` of the table satisfies
{name}`CatalogTable.Shaped`, and it has the rowid kind and the rowid alias of the table. Proof sketch:
only the NOT NULL flag of columns changes, which the layouts do not read. -/
theorem CatalogTable.withStrictKeys_shaped {table : CatalogTable} (draft : table.Draft) :
    table.withStrictKeys.Shaped ∧ table.withStrictKeys.withoutRowid = table.withoutRowid ∧
      table.withStrictKeys.rowidAlias = table.rowidAlias := by
  refine ⟨draft.shaped.of_layout table.withStrictKeys_layouts ?_ ?_ ?_, ?_, ?_⟩ <;>
    (unfold CatalogTable.withStrictKeys; split <;> rfl)

/-- For every table that satisfies {name}`CatalogTable.Shaped`, has no rowid alias in a WITHOUT ROWID
table, has the names of the definitions, at most as many columns as the limit, and a column that is not
generated: if the CHECK constraints and then the generated columns resolve to the table {lit}`third`,
and no definition has the name of the rowid, the table {lit}`third` is supported
({name}`CatalogTable.supported`). Proof sketch: the layouts, the keys and the alias stay
({name}`resolveTableChecks_keeps`, {name}`resolveGeneratedColumns_keeps`), so only the CHECK
constraints are new, and these read below the number of columns ({name}`resolveTableChecks_below`). -/
theorem CatalogTable.supported_of_finished {limits : Limits} {dqs : Bool} {name : Identifier}
    {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {first second third : CatalogTable} (shaped : first.Shaped)
    (aliasKind : first.rowidAlias.isSome = true → first.withoutRowid = false)
    (named : first.columns.map (·.name) = definitions.map (·.name))
    (within : first.columns.length ≤ limits.columns)
    (notGenerated : ¬(first.columns.all fun column => column.generated.isSome) = true)
    (ordinaryNames : (definitions.any fun definition => rowidName definition.name) = false)
    (checked : resolveTableChecks dqs (Scope.single name first.columns !first.withoutRowid) first definitions
      constraints = .ok second)
    (generated : resolveGeneratedColumns dqs (Scope.single name second.columns false) second definitions =
      .ok third) :
    third.supported limits = true := by
  have equal : first.columns.length = definitions.length := by simpa using congrArg List.length named
  obtain ⟨layout2, pk2, uk2, alias2, wr2⟩ := resolveTableChecks_keeps equal checked
  have equal2 : second.columns.length = definitions.length := by
    simpa [equal] using congrArg List.length layout2
  obtain ⟨layout3, checks3, tableChecks3, pk3, uk3, alias3, wr3⟩ := resolveGeneratedColumns_keeps equal2 generated
  have layouts : third.columns.map CatalogColumn.layout = first.columns.map CatalogColumn.layout :=
    layout3.trans layout2
  have length : third.columns.length = first.columns.length := by simpa using congrArg List.length layouts
  have names : third.columns.map (·.name) = definitions.map (·.name) := (names_eq_of_layout layouts).trans named
  have below := resolveTableChecks_below (Scope.single_bounded name first.columns _) (by
    rw [List.drop_of_length_le (by omega)]; simp) checked
  refine (CatalogTable.supported_iff_fields limits third).mpr ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro empty
    rw [empty] at length
    cases hfirst : first.columns with
    | nil => simp [hfirst] at notGenerated
    | cons head tail => simp [hfirst] at length
  · rw [folded_eq_of_names (names_eq_of_layout layouts)]; exact shaped.names
  · intro column member
    have inNames : column.name ∈ definitions.map (·.name) := by
      rw [← names]; exact List.mem_map_of_mem member
    obtain ⟨definition, inDefinitions, same⟩ := List.mem_map.mp inNames
    rw [← same]
    simpa using List.any_eq_false.mp ordinaryNames definition inDefinitions
  · intro position member
    rw [length, pk3, pk2] at *
    exact shaped.primaryKey position member
  · rw [length, uk3, uk2] at *
    exact shaped.uniqueKeys
  · intro position found
    rw [alias3, alias2] at found
    obtain ⟨key, aliased⟩ := shaped.alias position found
    obtain ⟨column, atPosition, noGenerated, integer⟩ := aliased.of_layout layouts
    exact ⟨pk3.trans (pk2.trans key), (wr3.trans wr2).trans (aliasKind (by rw [found]; rfl)),
      column, atPosition, noGenerated, integer⟩
  · have columnChecks : third.columns.flatMap (·.checks) = second.columns.flatMap (·.checks) := by
      rw [List.flatMap_def, List.flatMap_def, checks3]
    intro check member
    have : check ∈ second.allChecks := by
      simp only [CatalogTable.allChecks_eq, List.mem_append, columnChecks, tableChecks3] at member ⊢
      exact member
    simpa [Resolved.Expr.readsBelow_eq, length] using below check this

end Belay.Sqlite.Model
