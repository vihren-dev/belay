module

public import Belay.Sqlite.Model.Resolution.Ddl.ForeignKeyCheckNames
public import Belay.Sqlite.Model.Resolution.Ddl.PragmaResolution
import all Belay.Sqlite.Model.Resolution.Ddl.PragmaResolution
public import Belay.Sqlite.Model.Resolution.Ddl.PragmaQueries
import all Belay.Sqlite.Model.Resolution.Ddl.PragmaQueries
import all Belay.Sqlite.Model.Resolution.Ddl.ForeignKeyCheckNames
public import Belay.Sqlite.Model.Resolution.Write.StatementExpressions
import all Belay.Sqlite.Model.Resolution.Write.StatementExpressions
import all Belay.Sqlite.Model.Resolution.Select.QueryExpressions
import Belay.Sqlite.Model.Catalog.MoveForeignKeyLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.ChildLinkLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws

public section

set_option doc.verso true

/-! Separate preparation of the foreign-key check pragma from row validity. Compatible parent
schemas suffice for preparation, including when the child table has no rows. -/

namespace Belay.Sqlite.Model

/-- For every resolution state, the database-wide foreign-key pragma prepares as its row query
exactly when no catalog position has a mismatch. Missing parents do not count as mismatches.
This does not establish compatible parent schemas or valid row references. Proof sketch: the
resolver returns the query only when its finite list of mismatch errors is empty. -/
theorem resolvePragma_keyCheck_iff (state : ResolveState) :
    resolvePragma state (.foreignKeyCheck none) = .ok (keyCheckQuery none, state) ↔
      ∀ position < state.catalog.length, state.catalog.keyMismatch position = none := by
  have empty : (List.range state.catalog.length).filterMap state.catalog.keyMismatch = [] ↔
      ∀ position < state.catalog.length, state.catalog.keyMismatch position = none := by
    simp
  rw [← empty]
  unfold resolvePragma
  cases errors : (List.range state.catalog.length).filterMap state.catalog.keyMismatch with
  | nil => simp
  | cons first rest => cases rest <;> simp [keyCheckQuery]

/-- For every state and table name found at a position, the table-specific foreign-key pragma
prepares as its row query exactly when that position has no mismatch. Other tables impose no
condition; a missing referenced parent still permits preparation. Proof sketch: substitute the
lookup and inspect the optional prepare error. -/
theorem resolvePragma_tableKeyCheck_iff (state : ResolveState) (name : Identifier) (position : Nat)
    (shape : CatalogTable) (found : state.catalog.findTable name = some (position, shape)) :
    resolvePragma state (.foreignKeyCheck (some name)) = .ok (keyCheckQuery (some position), state) ↔
      state.catalog.keyMismatch position = none := by
  simp only [resolvePragma, found]
  cases state.catalog.keyMismatch position <;> simp [keyCheckQuery]

/-- Compatible parent schemas imply that every catalog position has no pragma mismatch,
for any supplied mapping. The converse fails when a parent is missing. Proof sketch: each
catalog child link comes from a declaration with a located selected parent; thus the pragma's
mismatch search finds nothing. -/
theorem Database.ParentSchemasCompatible.noMismatch {database : Database} {mapping : ForeignKeyMapping}
    (compatible : database.ParentSchemasCompatible mapping) (position : Nat) :
    database.catalog.keyMismatch position = none := by
  simp only [Catalog.keyMismatch, List.findSome?_eq_none_iff]
  intro link member
  obtain ⟨child, selected, shape, atShape, declared⟩ :=
    (database.catalog.mem_childLinks_iff position link).mp member
  let table : Table := { shape, rows := database.rows.getD position [] }
  have present : database.table position = some table := by simp [Database.table_eq, atShape, table]
  have compatibleTable := (Database.ParentSchemasCompatible_iff _ _).mp compatible position table present
  obtain ⟨located, same⟩ := (Table.ParentSchemasCompatible_iff _ _ _ _).mp compatibleTable link.key declared
  have target : link.parent.isLocated = true := by rw [selected, ← same]; exact located
  cases parent : link.parent with
  | located _ _ => rfl
  | missing => rfl
  | mismatch name => exact (ParentLink.ne_mismatch_of_located target name parent).elim

/-- A foreign-key check projects exactly the four pragma columns.
Proof sketch: Expand the pragma projection and simplify the lists of expressions it reads. -/
theorem keyCheckQuery_expressions (table : Option Nat) :
    (keyCheckQuery table).clockExpressions = [.column 0, .column 1, .column 2, .column 3] := by
  simp [keyCheckQuery, pragmaQuery, Resolved.Statement.clockExpressions, Resolved.Query.expressions,
    Resolved.Query.keptExpressions, Resolved.QuerySource.expressions, Resolved.Output.scalars,
    Resolved.Output.operands, foreignKeyCheckNames, List.range_succ]

/-- Every pragma query has just the pragma as an unconditional source.
Proof sketch: Reduce the source list of the generated pragma query. -/
theorem pragmaQuery_sources (rows : Resolved.PragmaRows) (names : List String) :
    (pragmaQuery rows names).sources = [{ kind := .inner, source := .pragma rows, condition := none }] := by rfl

/-- A foreign-key check resolves to the corresponding pragma scan.
Proof sketch: expand the resolved statement. -/
theorem keyCheckQuery_eq (table : Option Nat) :
    keyCheckQuery table = .query (pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames) [] := by rfl

/-- A pragma scan projects each named column in order. Proof sketch: expand the scan. -/
theorem pragmaQuery_eq (rows : Resolved.PragmaRows) (names : List String) :
    pragmaQuery rows names =
      { sources := [{ kind := .inner, source := .pragma rows, condition := none }], filter := none,
        aggregate := false, groupBy := [], columns := (List.range names.length).map fun position => .scalar (.column position),
        names, orderBy := [], offset := 0, limit := none } := by rfl

end Belay.Sqlite.Model
