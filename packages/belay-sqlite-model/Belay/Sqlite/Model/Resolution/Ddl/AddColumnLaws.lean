module

public import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.ValidSetLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Ddl.BoundsLaws
import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every resolution context, catalog, table name, table at a catalog position and column definition without
constraints: if the table's strictness admits the declared type ({name}`addColumnRestriction`), then a
successful resolution of ADD COLUMN gives a prepare error with the catalog unchanged, or the addition of
{name}`definedColumn` at the position of the table with the catalog that holds the column. A model
restriction cannot satisfy the success premise. The column has no {lit}`REFERENCES`, so the statement
does not refuse a populated table, whatever {lit}`enforced` is. Proof sketch: reduce the empty
constraint list, then split the remaining name and width checks. -/
theorem addColumn_resolution_cases {context : ResolveContext} {enforced : Bool} {catalog : Catalog}
    {tableName : Identifier} {definition : Syntax.ColumnDefinition} {position : Nat} {table : CatalogTable}
    {resolved : Resolved.Statement} {next : Catalog}
    (plain : definition.constraints = [])
    (admitted : addColumnRestriction table definition = none)
    (found : catalog.findTable tableName = some (position, table))
    (ok : resolveAddColumn context catalog enforced tableName definition = .ok (resolved, next)) :
    (∃ error, resolved = .prepareError error ∧ next = catalog) ∨
      (resolved = .addColumn position (definedColumn table.strict definition) false ∧
        next = catalog.addColumn position (definedColumn table.strict definition)) := by
  have metadata : addedColumn table.strict definition = some (definedColumn table.strict definition) := by
    simp [addedColumn, plain]
  have read : readDefaultValue (definedColumn table.strict definition) = .ok .null := rfl
  have fits : strictDefaultFits (definedColumn table.strict definition) = true := by
    unfold strictDefaultFits
    rw [read]
    cases (definedColumn table.strict definition).strictType with
    | none => rfl
    | some strictType => exact strictType.fits_null
  simp only [resolveAddColumn, found] at ok
  simp only [plain, admitted, metadata, fits] at ok
  simp only [addedGeneration, resolveAddedGeneration, Syntax.ColumnDefinition.generatedExpression, plain, List.findSome?_nil, List.any_nil, Bool.false_and,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte, columnChecks, List.zipIdx_nil,
    List.filterMapM_nil, addedForeignKeys, List.foldl_nil, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inl ⟨_, rfl, rfl⟩)
    | (cases ok; exact .inr ⟨by simp [definedColumn], rfl⟩)
    | cases ok

/-- A successfully read default that passes the strict check fits the declared column type.
Proof sketch: Substitute the successful read and split on the column's strict type. -/
theorem strictDefaultFits_of_read {column : CatalogColumn} {value : Value}
    (read : readDefaultValue column = .ok value) (fits : strictDefaultFits column = true) :
    column.strictType.all (·.fits value) = true := by
  simp only [strictDefaultFits, read] at fits
  cases kind : column.strictType <;> simp_all

/-- A newly defined column has a constant or absent default
({name}`CatalogColumn.nonConstantDefault` is false) and reads back as NULL.
Proof sketch: compute the two default checks before adding column constraints. -/
theorem definedColumn_defaults (strict : Bool) (definition : Syntax.ColumnDefinition) :
    (definedColumn strict definition).nonConstantDefault = false ∧
    readDefaultValue (definedColumn strict definition) = .ok .null := by
  exact ⟨rfl, rfl⟩

/-- A defined column keeps the requested name and has no generated expression.
Proof sketch: read both fields from the new column. -/
theorem definedColumn_fields (strict : Bool) (definition : Syntax.ColumnDefinition) :
    (definedColumn strict definition).name = definition.name ∧
    (definedColumn strict definition).generated = none := ⟨rfl, rfl⟩

/-- A defined column starts without NOT NULL or CHECK constraints.
Proof sketch: both fields take their default values. -/
theorem definedColumn_constraints (strict : Bool) (definition : Syntax.ColumnDefinition) :
    (definedColumn strict definition).notNull = false ∧ (definedColumn strict definition).checks = [] :=
  ⟨rfl, rfl⟩

/-! ADD COLUMN gives a valid catalog (ADR 0022, D3, slice 4): when the resolver of a script adds
a column to a table of a valid catalog, the catalog stays valid, and the default of the column fits
its strict type. The column has the name of its definition, and its CHECK constraints read below the
new width of the table ({lit}`columnChecks_below`). -/

/-- For every function on columns that keeps the name of the column, items, first column and last
column: if the function applied in turn over the items ({name}`List.foldlM` in {name}`Option`) gives the
last column, the last column has the name of the first. Proof sketch: induction over the items. -/
theorem foldlM_option_keeps_name {α : Type} {step : CatalogColumn → α → Option CatalogColumn}
    (keeps : ∀ column item result, step column item = some result → result.name = column.name) :
    ∀ (items : List α) (first last : CatalogColumn), items.foldlM step first = some last → last.name = first.name
  | [], first, last, ok => by simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at ok; subst ok; rfl
  | item :: rest, first, last, ok => by
    simp only [List.foldlM_cons] at ok
    cases hstep : step first item with
    | none => simp [hstep] at ok
    | some next =>
      simp only [hstep] at ok
      exact (foldlM_option_keeps_name keeps rest next last ok).trans (keeps _ _ _ hstep)

/-- For every strictness, column definition and column: if {name}`addedColumn` gives the column, the
column has the name of the definition. Proof sketch: the column starts as {name}`definedColumn`, which
has that name, and no constraint changes the name ({name}`foldlM_option_keeps_name`). -/
theorem addedColumn_name {strict : Bool} {definition : Syntax.ColumnDefinition} {column : CatalogColumn}
    (ok : addedColumn strict definition = some column) : column.name = definition.name := by
  refine (foldlM_option_keeps_name ?_ _ _ _ ok).trans rfl
  intro column constraint result same
  cases constraint <;> simp only [Option.some.injEq, Option.map_eq_some_iff] at same
  all_goals first
    | (subst same; rfl)
    | (obtain ⟨_, _, rfl⟩ := same; rfl)

/-- For every column, CHECK constraints, generation and foreign keys, {name}`strictDefaultFits` gives the same
answer for the column with the CHECK constraints, generation and foreign keys replaced. Proof sketch: the strict
type, declared type and default stay the same, preserving the storage affinity and read value. -/
theorem strictDefaultFits_with (column : CatalogColumn) (checks : List CheckConstraint)
    (generated : Option GeneratedColumn) (foreignKeys : List ForeignKey) :
    strictDefaultFits { column with checks, generated, foreignKeys } = strictDefaultFits column := by
  simp only [strictDefaultFits, readDefaultValue, CatalogColumn.affinity_eq]

/-- For every valid catalog, table found by {name}`Catalog.findTable` at a position, definition,
column, CHECK constraints, generation and foreign keys: if
* the name of the table is not reserved;
* the table has room for one more column under the column limit;
* the table has no column of the name of the definition ({name}`columnPosition`);
* the name of the definition is not a name of the rowid;
* {name}`addedColumn` gives the column from the definition and the strictness of the table;
* the CHECK constraints of the definition resolve ({name}`columnChecks`) to {lit}`checks`, over the scope
  of the table with the column appended;

then the catalog after {name}`Catalog.addColumn` of the column with these CHECK constraints and
foreign keys is valid. Proof sketch: the table with the column is supported
({name}`CatalogTable.supported_addColumn`); its CHECK constraints read below the new width
({name}`columnChecks_below`); {name}`Catalog.Valid.addColumn` ends the proof. -/
theorem Catalog.Valid.addColumnResolved {limits : Limits} {dqs : Bool} {catalog : Catalog} {position : Nat}
    {table : CatalogTable} {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {column : CatalogColumn} {checks : List CheckConstraint} {generated : Option GeneratedColumn} {foreignKeys : List ForeignKey}
    (valid : catalog.Valid limits) (found : catalog.findTable tableName = some (position, table))
    (notReserved : ¬reservedName tableName = true)
    (fits : ¬table.columns.length + 1 > limits.columns)
    (fresh : ¬(columnPosition table.columns definition.name).isSome = true)
    (ordinary : ¬rowidName definition.name = true)
    (added : addedColumn table.strict definition = some column)
    (checked : columnChecks dqs (Scope.single tableName (table.columns ++ [column]) !table.withoutRowid)
      definition = .ok checks) :
    (catalog.addColumn position { column with checks, generated, foreignKeys }).Valid limits := by
  have present := Catalog.tableAt_of_findTable found
  obtain ⟨object, atPosition, entry, folded⟩ := Catalog.findTable_some catalog _ position table found
  refine valid.addColumn present _ ?_ ?_
  · intro other same
    rw [atPosition] at same
    cases same
    rw [reservedName_of_folded folded]
    simpa only [Bool.not_eq_true] using notReserved
  · refine CatalogTable.supported_addColumn (valid.tableSupported present) (by omega) ?_ ?_ ?_
    · simpa [addedColumn_name added] using fresh
    · simpa [addedColumn_name added] using ordinary
    · intro check member
      have below := columnChecks_below (Scope.single_bounded tableName (table.columns ++ [column]) _) checked
      simpa [Resolved.Expr.readsBelow_eq] using below check member

/-- For every context, valid catalog and successful resolution of ALTER TABLE ADD COLUMN, the catalog
after the resolution is valid. Proof sketch: split every branch of the resolver. A prepare error
returns the catalog, and a model restriction is no success. The branch that adds the column is
{name}`Catalog.Valid.addColumnResolved`.
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. -/
theorem resolveAddColumn_valid (context : ResolveContext) (enforced : Bool) (catalog after : Catalog) (tableName : Identifier)
    (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    (valid : catalog.Valid context.profile.limits)
    {owner : Identifier}
    (ok : resolveAddColumn context catalog enforced tableName definition owner = .ok (statement, after)) :
    after.Valid context.profile.limits := by
  unfold resolveAddColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; done)
    | (cases ok
       exact Catalog.Valid.addColumnResolved valid (by assumption) (by assumption) (by assumption)
         (by assumption) (by assumption) (by assumption) (by assumption))

/-- For every context, catalog, table, definition, statement and column: if the resolution of
ALTER TABLE ADD COLUMN succeeds with a statement that adds the column at a position, the default
of the column fits its strict type ({name}`strictDefaultFits`). Proof sketch: split every branch of the
resolver. The branch that adds the column is the one that did not refuse
{lit}`!strictDefaultFits`, and the CHECK constraints, generation and foreign keys do not change the answer
({name}`strictDefaultFits_with`).
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. The refusal field of the resolved statement is any Boolean. -/
theorem resolveAddColumn_strictDefaultFits (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (position : Nat) (column : CatalogColumn) (refuses : Bool)
    (ok : resolveAddColumn context catalog enforced tableName definition = .ok (.addColumn position column refuses, after)) :
    strictDefaultFits column = true := by
  unfold resolveAddColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq, Resolved.Statement.addColumn.injEq] at ok
       obtain ⟨⟨_, rfl, _⟩, _⟩ := ok
       rw [strictDefaultFits_with]
       simpa using (by assumption : ¬(!strictDefaultFits _) = true))

/-! Laws of the defaults that old rows read after ADD COLUMN: the value that
{name}`readDefaultValue` gives is already stored with the column's affinity. These laws are kept
apart from the default-reading and value-storage definitions, so execution does not import the
laws of {lit}`Value.store`. -/

/-- For every column and value, if {name}`readDefaultValue` returns that value,
storing it with the column's affinity leaves it unchanged. An error return
satisfies no premise. The proof splits the stored default forms: no default reads NULL,
and a literal default reads its value stored with the affinity
({name}`Value.store_store`). -/
theorem readDefaultValue_stored (column : CatalogColumn) (value : Value)
    (accepted : readDefaultValue column = .ok value) : Value.store column.affinity value = value := by
  unfold readDefaultValue at accepted
  split at accepted
  · cases accepted; exact Value.store_null _
  · cases accepted; exact Value.store_store _ _
  all_goals cases accepted

end Belay.Sqlite.Model
