module

import Belay.Sqlite.Model.Resolution.Write.ConflictPolicy
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Schema renames need the same automatic index names as integrity checks. -/

namespace Belay.Sqlite.Model

/-- The name that SQLite gives to the index number {lit}`number` of a constraint of table
{lit}`table`: {lit}`sqlite_autoindex_t_1` for the first one. -/
def autoindexName (table : Identifier) (number : Nat) : Identifier :=
  ⟨bytes! "sqlite_autoindex_" ++ table.bytes ++ [95] ++ (toString number).toUTF8.toList⟩

/-- Whether SQLite keeps an index for the primary key of the table: the table has a primary
key that is not its rowid alias. -/
def CatalogTable.primaryIndexed (table : CatalogTable) : Bool :=
  !table.primaryKey.isEmpty && !(table.rowidAlias.isSome && table.primaryKey == table.rowidAlias.toList)

/-- The keys of the indexes of the constraints of the table in the order in which SQLite
creates them, each with whether it is a {lit}`REPLACE` index and whether it is the primary
key: the UNIQUE keys, with the primary key after the first
{name}`CatalogTable.uniqueBeforePrimary` of them when it has an index
({name}`CatalogTable.primaryIndexed`). -/
def CatalogTable.constraintKeys (table : CatalogTable) : List (List Nat × Bool × Bool) :=
  let uniques := table.uniqueKeys.zipIdx.map fun (positions, index) =>
    (positions, table.uniqueAlgorithm index == some .replace, false)
  if table.primaryIndexed then
    uniques.take table.uniqueBeforePrimary ++ [(table.primaryKey, table.primaryKeyAlgorithm == some .replace, true)] ++
      uniques.drop table.uniqueBeforePrimary
  else uniques

end Belay.Sqlite.Model
