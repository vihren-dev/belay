module

import Belay.Sqlite.Model.Catalog.DatabaseFactChecksLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.ForeignKeyMapping

public section

set_option doc.verso true

/-! Compatibility with the catalog's parent choices, including for empty child tables. -/

namespace Belay.Sqlite.Model

/-- For every foreign key declared by the table, the supplied parent is located and equals
the catalog's selection. Empty tables still require compatible parent schemas. A table without
foreign keys requires nothing. -/
def Table.ParentSchemasCompatible (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : Prop :=
  ∀ key ∈ table.shape.allForeignKeys,
    (mapping.parent position key).isLocated = true ∧ mapping.parent position key = catalog.parentLink key

/-- Every declared foreign key in every table satisfies {name}`Table.ParentSchemasCompatible`.
This depends on declarations and selected parent keys, regardless of stored rows. A database
without foreign keys satisfies it. -/
def Database.ParentSchemasCompatible (mapping : ForeignKeyMapping) (database : Database) : Prop :=
  database.EveryTable fun position table => table.ParentSchemasCompatible mapping database.catalog position

/-- Execute {name}`Table.ParentSchemasCompatible`, including declarations without child rows. -/
def Table.parentSchemasCompatible (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : Bool :=
  table.shape.allForeignKeys.all fun key =>
    (mapping.parent position key).isLocated && mapping.parent position key == catalog.parentLink key

/-- For every mapping, catalog, position and table, the schema check returns true exactly when
{name}`Table.ParentSchemasCompatible` holds. Proof sketch: expand the finite check and equality. -/
theorem Table.parentSchemasCompatible_iff (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : table.parentSchemasCompatible mapping catalog position = true ↔
      table.ParentSchemasCompatible mapping catalog position := by
  simp [Table.parentSchemasCompatible, Table.ParentSchemasCompatible]

/-- Decide a table's parent-schema fact with its executable check. -/
instance Table.decidableParentSchemasCompatible (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : Decidable (table.ParentSchemasCompatible mapping catalog position) :=
  decidable_of_iff _ (table.parentSchemasCompatible_iff mapping catalog position)

/-- Check {name}`Database.ParentSchemasCompatible` at every table position. -/
def Database.parentSchemasCompatible (mapping : ForeignKeyMapping) (database : Database) : Bool :=
  database.everyTable fun position table => table.parentSchemasCompatible mapping database.catalog position

/-- For every mapping and database, the database schema check returns true exactly when every
table satisfies the schema atom. Proof sketch: apply the finite table traversal equivalence. -/
theorem Database.parentSchemasCompatible_iff (mapping : ForeignKeyMapping) (database : Database) :
    database.parentSchemasCompatible mapping = true ↔ database.ParentSchemasCompatible mapping :=
  database.everyTable_iff fun position table => table.parentSchemasCompatible_iff mapping database.catalog position

/-- Decide the database parent-schema fact with its executable check. -/
instance Database.decidableParentSchemasCompatible (mapping : ForeignKeyMapping) (database : Database) :
    Decidable (database.ParentSchemasCompatible mapping) :=
  decidable_of_iff _ (database.parentSchemasCompatible_iff mapping)

/-- For every table, mapping, position and catalog, the parent schemas are
compatible exactly when each declared parent is located and matches the catalog selection.
Proof sketch: unfold the table predicate. -/
theorem Table.ParentSchemasCompatible_iff (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) :
    table.ParentSchemasCompatible mapping catalog position ↔
      ∀ key ∈ table.shape.allForeignKeys,
        (mapping.parent position key).isLocated = true ∧ mapping.parent position key = catalog.parentLink key := Iff.rfl

/-- For every mapping and database, the database predicate holds exactly when
each table at its stored position has the corresponding property. Proof sketch:
unfold the database predicate and apply {name}`Database.EveryTable_iff`. -/
theorem Database.ParentSchemasCompatible_iff (mapping : ForeignKeyMapping) (database : Database) :
    database.ParentSchemasCompatible mapping ↔ ∀ position table, database.table position = some table →
      table.ParentSchemasCompatible mapping database.catalog position :=
  database.EveryTable_iff _

end Belay.Sqlite.Model
