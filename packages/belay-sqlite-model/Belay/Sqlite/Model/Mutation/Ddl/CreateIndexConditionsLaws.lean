module

public import Belay.Sqlite.Model.Mutation.Ddl.CreateIndexConditions
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Resolution.Ddl.IndexTerms
import all Belay.Sqlite.Model.Mutation.Ddl.CreateIndexConditions

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The conditions hold exactly when the table exists, neither the table name nor the index
name is reserved, the index name is unused in the catalog, the keys and filter resolve in the
table scope, and the stored rows satisfy the uniqueness check if the index is unique.
Proof sketch: unfold the success condition for the supplied index. -/
theorem createIndexConditions_iff (context : ResolveContext) (database : Database)
    (name : Identifier) (unique : Bool) (tableName : Identifier)
    (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) :
    CreateIndexConditions context database name unique tableName terms filter ↔
  ∃ position table keys resolvedFilter,
    database.catalog.findTable tableName = some (position, table) ∧
    reservedName tableName = false ∧ reservedName name = false ∧ database.catalog.find name = none ∧
    indexKeys context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) table.columns terms = .ok keys ∧
    indexFilter context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) filter = .ok resolvedFilter ∧
    (unique = true → LiteralData.uniqueRows
      ({ table := position, keys, unique, filter := resolvedFilter } : CatalogIndex).uniqueKey
      (database.rows.getD position []) = true) := Iff.rfl

end Belay.Sqlite.Model
