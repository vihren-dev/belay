module

import all Belay.Sqlite.Model.Catalog.CatalogObjects
public import Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.Catalog
import Belay.Sqlite.Model.Catalog.SupportedNameLaws

import Belay.Sqlite.Model.Catalog.CatalogValidLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws

public section

set_option doc.verso true

/-! {lit}`CatalogTable.supported` as a list of facts (ADR 0022, D3, slice 4). The check is a
conjunction of Boolean tests; the resolver facts prove and use the facts one by one. -/

namespace Belay.Sqlite.Model

/-- The facts that {name}`CatalogTable.supported` checks, for the given limits and table:
* the table has a column, and at most as many as the limits allow;
* no two columns have the same folded name, and no column has a name of the rowid;
* each position of the primary key is below the number of columns;
* each key of {name}`CatalogTable.uniqueKeys` is not empty and has only positions below the number of columns;
* a rowid alias at a position is the whole primary key, in a table that is not WITHOUT ROWID, and its
  column is not generated and has INTEGER affinity;
* each CHECK constraint reads only columns below the number of columns. -/
def CatalogTable.SupportedFacts (limits : Limits) (table : CatalogTable) : Prop :=
  table.columns ≠ [] ∧ table.columns.length ≤ limits.columns ∧
    (table.columns.map (·.name.folded)).Nodup ∧ (∀ column ∈ table.columns, rowidName column.name = false) ∧
    (∀ position ∈ table.primaryKey, position < table.columns.length) ∧
    (∀ key ∈ table.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < table.columns.length) ∧
    (∀ position, table.rowidAlias = some position → table.primaryKey = [position] ∧ table.withoutRowid = false ∧
      ∃ column, table.columns[position]? = some column ∧ column.generated = none ∧ column.affinity = .integer) ∧
    (∀ check ∈ table.allChecks, check.condition.readsBelow table.columns.length = true)

/-- For every table and limits, {name}`CatalogTable.supported` holds exactly when the table has the
facts of {name}`CatalogTable.SupportedFacts`. Proof sketch: unfold the Boolean tests into their
propositions; the names without duplicates are unique exactly when the folded names are
({name}`length_eraseDups_iff`). -/
theorem CatalogTable.supported_iff (limits : Limits) (table : CatalogTable) :
    table.supported limits = true ↔ table.SupportedFacts limits := by
  have names := (length_eraseDups_iff _ (table.columns.map (·.name.folded)) rfl).2
  simp only [List.length_map] at names
  have alias : table.aliasSupported = true ↔ ∀ position, table.rowidAlias = some position →
      table.primaryKey = [position] ∧ table.withoutRowid = false ∧
        ∃ column, table.columns[position]? = some column ∧ column.generated = none ∧
          column.affinity = .integer := by
    unfold CatalogTable.aliasSupported
    cases hrow : table.rowidAlias with
    | none => simp
    | some position =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.any_eq_true, Option.some.injEq,
        forall_eq', Option.isNone_iff_eq_none, beq_iff_eq]
      constructor
      · rintro ⟨⟨key, off⟩, column, found, none, integer⟩
        exact ⟨key, off, column, found, none, integer⟩
      · rintro ⟨key, off, column, found, none, integer⟩
        exact ⟨⟨key, off⟩, column, found, none, integer⟩
  unfold CatalogTable.supported CatalogTable.checksReadBelow supportedKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff,
    List.all_eq_true, Bool.or_eq_true, ne_eq, names, alias, CatalogTable.SupportedFacts]
  have primary : (table.primaryKey = [] ∨ table.primaryKey.isEmpty = false ∧
      ∀ position ∈ table.primaryKey, position < table.columns.length) ↔
      ∀ position ∈ table.primaryKey, position < table.columns.length := by
    cases table.primaryKey <;> simp
  have rowid : (table.columns.any fun column => rowidName column.name) = false ↔
      ∀ column ∈ table.columns, rowidName column.name = false := by simp
  rw [primary, rowid]
  simp only [and_assoc]
  simp

/-- For every supported table with a rowid alias, the alias belongs to its primary key.
Proof sketch: {name}`CatalogTable.supported_iff` gives that singleton primary key. -/
theorem CatalogTable.alias_primaryKey {shape : CatalogTable} {limits : Limits}
    (supported : shape.supported limits = true) {alias : Nat} (found : shape.rowidAlias = some alias) :
    alias ∈ shape.primaryKey := by
  have facts := (shape.supported_iff limits).mp supported
  have key := (facts.2.2.2.2.2.2.1 alias found).1
  simp [key]

/-- For every limits, database with a valid catalog, target and table at the target: the column of the
rowid alias of the table, if there is one, is not generated. Proof sketch: a supported table has that fact
({name}`CatalogTable.SupportedFacts`). -/
theorem Database.aliasUngenerated {limits : Limits} {database : Database} (valid : database.catalog.Valid limits)
    {target : Nat} {table : Table} (found : database.table target = some table) :
    ∀ position, table.shape.rowidAlias = some position →
      ∃ column, table.shape.columns[position]? = some column ∧ column.generated = none := by
  obtain ⟨_, _, _, _, _, _, alias, _⟩ := (CatalogTable.supported_iff _ _).mp
    (valid.tableSupported (Database.tableAt_of_table found))
  intro position same
  obtain ⟨_, _, column, atColumn, ungenerated, _⟩ := alias position same
  exact ⟨column, atColumn, ungenerated⟩

/-- A supported rowid alias names a column with integer affinity.
Proof sketch: take the column witness from the alias clause of the support facts. -/
theorem CatalogTable.alias_integer {shape : CatalogTable} {limits : Limits}
    (supported : shape.supported limits = true) {position : Nat} (found : shape.rowidAlias = some position) :
    ∃ column, shape.columns[position]? = some column ∧ column.affinity = .integer := by
  have facts := (shape.supported_iff limits).mp supported
  obtain ⟨_, _, column, atColumn, _, affinity⟩ := facts.2.2.2.2.2.2.1 position found
  exact ⟨column, atColumn, affinity⟩

/-- The individual checks that establish support for a newly resolved table.
Expand the facts from {name}`CatalogTable.supported_iff`. -/
theorem CatalogTable.supported_iff_fields (limits : Limits) (table : CatalogTable) :
    table.supported limits = true ↔
      table.columns ≠ [] ∧ table.columns.length ≤ limits.columns ∧
        (table.columns.map (·.name.folded)).Nodup ∧ (∀ column ∈ table.columns, rowidName column.name = false) ∧
        (∀ position ∈ table.primaryKey, position < table.columns.length) ∧
        (∀ key ∈ table.uniqueKeys, key ≠ [] ∧ ∀ position ∈ key, position < table.columns.length) ∧
        (∀ position, table.rowidAlias = some position → table.primaryKey = [position] ∧ table.withoutRowid = false ∧
          ∃ column, table.columns[position]? = some column ∧ column.generated = none ∧ column.affinity = .integer) ∧
        (∀ check ∈ table.allChecks, check.condition.readsBelow table.columns.length = true) :=
  table.supported_iff limits

/-- Recording spelling and inline UNIQUE positions preserves every support test.
Neither field occurs in the definition of support. -/
theorem CatalogTable.supported_spelling (limits : Limits) (table : CatalogTable)
    (inlineUnique : List Nat) (exactNames : Bool) :
    ({ table with inlineUnique, exactNames } : CatalogTable).supported limits = table.supported limits := by rfl

/-- A fresh, ordinary table name and a supported table satisfy the catalog append rule.
Proof sketch: Use the catalog append rule. The ordinary name leaves only the supplied table support test. -/
theorem Catalog.Valid.appendTable {limits : Limits} {catalog : Catalog} {name : Identifier} {table : CatalogTable}
    (valid : catalog.Valid limits) (fresh : catalog.find name = none) (ordinary : reservedName name = false)
    (supported : table.supported limits = true) : (catalog.createTable name table).Valid limits := by
  refine valid.append { name, entry := .table table } (fun _ => fresh) ?_
  simp only [CatalogObject.supported, ordinary, Bool.not_false, Bool.true_or, Bool.and_true]
  exact supported

end Belay.Sqlite.Model
