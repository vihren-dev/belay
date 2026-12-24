module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Resolution.Ddl.Pragma
public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Resolution.Ddl.Pragma
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries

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

/-! A pragma either changes a setting or leaves the state and catalog unchanged. -/

/-- For every state and pragma that resolves, one of these holds:

* the result is a setting with a value, and the next state is the state with the setting at
  that value ({name}`ResolveState.set`);
* the next state is the state, the resolved statement leaves the catalog as it is
  ({name}`Resolved.Statement.applyCatalog`), and it is not control
  ({name}`Resolved.Statement.isControl`).

Proof sketch: by cases on the pragma; each branch is a definition. -/
theorem resolvePragma_cases {state next : ResolveState} {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    (ok : resolvePragma state pragma = .ok (resolved, next)) :
    (∃ setting on, resolved = .setting setting on ∧ next = state.set on setting) ∨
      (next = state ∧ resolved.applyCatalog state.catalog = state.catalog ∧ resolved.isControl = false) := by
  unfold resolvePragma at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inl ⟨_, _, rfl, rfl⟩)
    | (cases ok; exact .inr ⟨rfl, rfl, rfl⟩)
    | cases ok

/-! Read-only pragmas resolve to queries or preparation errors. -/

/-- For every state, pragma that only reads ({name}`Syntax.Pragma.readsOnly`) and result of its resolution:
the resolved statement is a query or a prepare error. In plain words, a pragma without a value never
resolves to a statement that writes. Proof sketch: by cases on the pragma; the rows of each pragma are a
query ({name}`pragmaQuery`), and a refused one is a prepare error. -/
theorem resolvePragma_readOnly {state next : ResolveState} {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    (reads : pragma.readsOnly = true) (ok : resolvePragma state pragma = .ok (resolved, next)) :
    (∃ query subqueries, resolved = .query query subqueries) ∨ ∃ error, resolved = .prepareError error := by
  cases pragma with
  | setting setting value =>
    cases value with
    | some on => simp [Syntax.Pragma.readsOnly_setting_some] at reads
    | none =>
      simp only [resolvePragma, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact .inl ⟨_, _, rfl⟩
  | tableInfo table =>
    unfold resolvePragma at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .inl ⟨_, _, rfl⟩)
      | (cases ok; exact .inr ⟨_, rfl⟩)
      | cases ok
  | foreignKeyList table =>
    simp only [resolvePragma, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact .inl ⟨_, _, rfl⟩
  | check quick limit table =>
    unfold resolvePragma at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .inl ⟨_, _, rfl⟩)
      | (cases ok; exact .inr ⟨_, rfl⟩)
      | cases ok
  | foreignKeyCheck table =>
    unfold resolvePragma at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .inl ⟨_, _, rfl⟩)
      | (cases ok; exact .inr ⟨_, rfl⟩)
      | cases ok

/-- For every context, state, pragma that only reads and result of the resolution of the pragma as a
statement: the resolved statement is a query or a prepare error. In plain words, as
{name}`resolvePragma_readOnly`, also for the metadata of a view. Proof sketch: the view branch gives a
query of the columns of the view or a prepare error, and the other branches are
{name}`resolvePragma_readOnly`. -/
theorem resolveStatementPragma_readOnly {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement} (reads : pragma.readsOnly = true)
    (ok : resolveStatementPragma context state pragma = .ok (resolved, next)) :
    (∃ query subqueries, resolved = .query query subqueries) ∨ ∃ error, resolved = .prepareError error := by
  unfold resolveStatementPragma at ok
  split at ok
  · split at ok
    · unfold resolveViewTableInfo at ok
      cases read : viewColumns context state.catalog _ with
      | ok columns =>
        rw [read] at ok
        cases ok
        exact .inl ⟨_, _, rfl⟩
      | error issue =>
        rw [read] at ok
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError, Except.map] at ok
          cases ok
          exact .inr ⟨_, rfl⟩
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict, Except.map] at ok
          · cases ok
            exact .inr ⟨_, rfl⟩
          · cases ok
    · exact resolvePragma_readOnly reads ok
  all_goals exact resolvePragma_readOnly reads ok

/-! A view pragma can report a preparation error without changing the catalog. -/

/-- For every context, state and table choice, the statement resolution of
{lit}`PRAGMA foreign_key_check` is {name}`resolvePragma`: a view-aware table_info does not
change it. Proof sketch: the definition has a separate case for table_info only. -/
theorem resolveStatementPragma_foreignKeyCheck (context : ResolveContext) (state : ResolveState)
    (table : Option Identifier) :
    resolveStatementPragma context state (.foreignKeyCheck table) = resolvePragma state (.foreignKeyCheck table) := by rfl

/-- The statement-level form of {name}`resolvePragma_cases`: for every context, state and pragma
that resolves, either a setting with a value sets the state, or the next state is the state, the
catalog is unchanged and the statement is not control. Proof sketch: a view branch yields a query
or a prepare error with the state unchanged; the other pragmas are {name}`resolvePragma_cases`. -/
theorem resolveStatementPragma_cases {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    {env : ReadEnvironment}
    (ok : resolveStatementPragma context state pragma env = .ok (resolved, next)) :
    (∃ setting on, resolved = .setting setting on ∧ next = state.set on setting) ∨
      (next = state ∧ resolved.applyCatalog state.catalog = state.catalog ∧ resolved.isControl = false) := by
  unfold resolveStatementPragma at ok
  split at ok
  · split at ok
    · rename_i table found
      unfold resolveViewTableInfo at ok
      cases read : viewColumns context state.catalog table env with
      | ok columns =>
        rw [read] at ok
        cases ok
        exact .inr ⟨rfl, rfl, rfl⟩
      | error issue =>
        rw [read] at ok
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError, Except.map] at ok
          cases ok
          exact .inr ⟨rfl, rfl, rfl⟩
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict, Except.map] at ok
          · cases ok
            exact .inr ⟨rfl, rfl, rfl⟩
          · cases ok
    · exact resolvePragma_cases ok
  all_goals exact resolvePragma_cases ok

end Belay.Sqlite.Model
