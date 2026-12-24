module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.SourceExpansion
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! SQLite's special binding of a recursive source in the trailing UNION terms of a
CTE. This binding happens before ordinary WITH lookup, including inner name shadowing. -/

namespace Belay.Sqlite.Model

/-- Separate a CTE's nonrecursive anchor from its trailing recursive UNION terms.
A term binds an unqualified direct FROM reference to the CTE being expanded when the
operator is the last UNION or UNION ALL operator. The walk stops at the first term
without that binding. A second direct reference in one term is a SQLite error.
This follows {lit}`resolveFromTermToCte`; it is not a search of arbitrary name text. -/
def commonTableRecursiveTerms (written : List Syntax.Subquery) (definition : Syntax.CommonTable)
    (query : Syntax.Subquery) : Except CommonTableError (Syntax.Subquery × List Nat) := do
  let some compound := query.compound | return (query, [])
  let some (lastOperator, _) := compound.rest.getLast? | return (query, [])
  unless lastOperator == .union || lastOperator == .unionAll do return (query, [])
  let mut recursive : List Nat := []
  for (operator, index) in compound.rest.reverse do
    if operator != lastOperator then break
    let some term := written[index]? | break
    let bound := (term.source.toList ++ term.joins.map (·.source)).filter fun source =>
      source.query.isNone && source.table.sameName definition.name
    if bound.isEmpty then break
    if bound.length > 1 then throw (.repeatedTable definition.name)
    recursive := recursive ++ [index]
  let anchor := { compound with rest := compound.rest.filter fun (_, index) => !recursive.contains index }
  return ({ query with compound := some anchor }, recursive)

/-! Instantiate CTE and stored-view uses as indexed derived sources. The copied parent relation
supplies each use's outer columns; name lookup uses the definition's written parent relation. -/

/-- Whether a function name is one of the pragma table functions that the model reads in the current
catalog ({lit}`pragma_table_info` and {lit}`pragma_foreign_key_list`). The body of a view of the initial database
may not call them: SQLite refuses such a view as an unsafe use of a virtual table, and the model would read the
wrong catalog. -/
def isPragmaTableFunction (name : Identifier) : Bool :=
  name.isKeyword (bytes! "pragma_table_info") || name.isKeyword (bytes! "pragma_foreign_key_list")

/-- Copy one query and its ordinary children, expanding CTE and view sources in FROM order.
The bounded walk follows the finite syntax graph; active definitions detect circular uses.
The returned local mapping also rewrites expression indexes of a surrounding write.
Entering a stored definition resets CTE lookup to its own syntax. The separate
active-view positions detect cycles across that scope boundary; copied parent indexes
still describe the use site. Early stored-syntax restrictions point at that use.
{lit}`skipped` removes recursive terms while the anchor is checked; {lit}`recursiveSource`
provides only their preparation-time output names. Such queries always end in a recursion
restriction and never supply fabricated rows to evaluation. Empty argument parentheses
on a recursive source are accepted by SQLite; nonempty arguments remain restricted because
their special preparation order is outside the supported nonrecursive forms.

The copy resolves the plain tables and the sources of every query once, to find the errors that
SQLite finds before it resolves the statement. The names it decides are recorded; the caller
keeps them only when the copy fails ({name}`Traced.keepOnFailure`), because the resolution of the
copied statement records them again. A name inside a stored view is recorded at the use site of
the view.

The optional {lit}`initial` is the catalog of the initial database of a two-state query. A source with the schema
name {lit}`before` finds its view there, and {lit}`inInitial` says that the query is the body of such a view:
its table names that no WITH definition of the body hides read the initial catalog too, so that the copy carries the
schema name {lit}`before` and never captures a current table. A function call such as {lit}`json_each('[1]')`
is no table name: it keeps no mark, and a view with its name is looked up in the initial catalog only. The
later resolution of the copy reads a function call in the current catalog, so a call whose name is a view
of the current catalog only, and a call of {lit}`pragma_table_info` or {lit}`pragma_foreign_key_list`, is the
restriction {name}`RestrictionKind.initialDatabase` (SQLite refuses a view over a pragma function in an
attached database as an unsafe use of a virtual table). An active view is its position with the
database that it is in, so equal positions of the two catalogs are not one view. -/
def copyCommonTableQuery (catalog : Catalog) (field : Nat) (initial : Option Catalog := none) (inInitial : Bool := false)
    (env : ReadEnvironment := {}) (fixed : Option SchemaId := none) :
    List Syntax.Subquery → Nat → Option Nat → Option Nat → List (Nat × CommonTableError) →
      List ObjectRef → Syntax.Subquery →
      List Nat → Option (Identifier × List Identifier) → CommonTableCopyM (Syntax.Subquery × List (Nat × Nat))
  | _, 0, owner, _, _, _, _, _, _ => throw (.value (.restriction ([field] ++ owner.toList) .subqueryHere))
  | written, fuel + 1, owner, copiedOwner, active, activeViews, query, skipped, recursiveSource => do
    let children := (List.range written.length).filter fun index =>
      (written[index]?).any fun child => child.parent == owner && child.commonTable.isNone && !skipped.contains index
    let mapping ← children.mapM fun index => do return (index, ← reserveCommonTableQuery index)
    let mapped ← liftM (reindexCommonTableQuery field owner mapping query)
    let copyChild := fun original => do
      let some index := mapping.lookup original |
        throw (SourceIssue.value (.restriction ([field] ++ owner.toList) .subqueryHere))
      unless (← get).filled.contains index do
        let some body := written[original]? |
          throw (SourceIssue.value (.restriction [field, original] .subqueryHere))
        let (body, _) ← copyCommonTableQuery catalog field initial inInitial env fixed written fuel (some original) (some index) active activeViews body [] none
        fillCommonTableQuery index { body with parent := copiedOwner }
      return index
    let copySource := fun (path : List Nat) (source : Syntax.TableReference) => do
      let mappedSource ← liftM (source.reindexM fun index => match mapping.lookup index with
        | some copied => Except.ok copied
        | none => Except.error (SourceIssue.value (.restriction ([field] ++ owner.toList) .subqueryHere)))
      if let some child := source.query then
        let _ ← copyChild child
        return mappedSource
      if let some (name, columns) := recursiveSource then
        if source.schema.isNone && source.table.sameName name then
          if source.arguments.any (!·.isEmpty) then
            throw (SourceIssue.value (.restriction
              ((if let some index := owner then [field, index] else []) ++ path) .recursiveCommonTable))
          let index ← reserveCommonTableQuery (owner.getD 0)
          fillCommonTableQuery index { commonTablePlaceholder with
            columns := columns.map fun column => .expression .null (some column) column.text
            parent := copiedOwner }
          return { mappedSource with query := some index, alias := some (source.alias.getD name), arguments := none }
      match (if source.schema.isSome then none else findCommonTable written source.table (written.length + 1) owner) with
      | none =>
        let usePath := (if let some index := owner then [field, index] else []) ++ path
        let reads := (source.readsInitial && initial.isSome) ||
          (inInitial && source.arguments.isNone &&
            (source.schema.isNone || source.schema.any (·.sameName Schemas.mainName)))
        let tagged := if reads then { mappedSource with schema := some Syntax.initialSchemaName }
          else if source.arguments.isNone && source.schema.isNone then
            { mappedSource with schema := fixed.map env.name }
          else mappedSource
        let lookup := if reads || inInitial then initial.map (SchemaId.main, ·) else env.lookup catalog tagged
        match lookup.bind fun (slot, found) => (found.findView source.table).map (slot, found, ·) with
        | none =>
          if inInitial && source.arguments.isSome && source.schema.isNone && ((catalog.findView source.table).isSome
              || isPragmaTableFunction source.table) then
            throw (SourceIssue.value (.restriction usePath .initialDatabase))
          let _ ← liftM (resolveReferenceTraced catalog usePath tagged (initial := initial) (env := env))
          return tagged
        | some (slot, viewCatalog, position, view) =>
          if source.arguments.isSome then
            throw (SourceIssue.value (.prepare (.view (.functionCall source.table))))
          let name := (viewCatalog[position]?.map (·.name)).getD source.table
          let ref : ObjectRef := ⟨if reads then .initial slot else .current slot, position⟩
          let pinned := if env.catalogs.isSome && !reads && slot != .temp then some slot else none
          if activeViews.contains ref then
            throw (SourceIssue.value (.prepare (.view (.circular name))))
          let _ ← liftM (checkCommonTableSyntax field view.subqueries)
          let index ← reserveCommonTableQuery (owner.getD 0)
          let (body, _) ← fun state =>
            (((copyCommonTableQuery catalog field initial reads env pinned view.subqueries fuel none (some index) []
              (ref :: activeViews) view.query [] none).run state).mapError fun
                | .noSuchTable missing => .value (.prepare (.noSuchSource
                    (if reads || env.catalogs.isSome then missing else ⟨bytes! "main." ++ missing.bytes⟩)))
                | .value (.restriction _ kind) => .value (.restriction usePath kind)
                | .value (.prepare error) => .value (.prepare error)).mapOccurrences
                  fun occurrence => { occurrence with path := usePath, exact := false }
          fillCommonTableQuery index { body with parent := copiedOwner }
          modify fun state => { state with
            viewRoots := (index, name) :: state.viewRoots
            definitionKinds := (index, .storedView, some ref) :: state.definitionKinds
            columnNames := match view.columns with
              | some names => (index, names) :: state.columnNames
              | none => state.columnNames
            viewUsePaths := ((List.range (state.queries.size - index)).map
              (fun offset => (index + offset, usePath))) ++ state.viewUsePaths }
          return { tagged with query := some index, alias := some (source.alias.getD name) }
      | some definitionIndex =>
        let some body := written[definitionIndex]? |
          throw (SourceIssue.value (.restriction [field, definitionIndex] .subqueryHere))
        let some definition := body.commonTable |
          throw (SourceIssue.value (.restriction [field, definitionIndex] .subqueryHere))
        if let some error := active.lookup definitionIndex then
          throw (SourceIssue.value (.prepare (.commonTable error)))
        if source.arguments.isSome then
          throw (SourceIssue.value (.prepare (.commonTable (.functionCall source.table))))
        let recursiveOperator := ((body.compound.bind fun compound => compound.rest.getLast?).map Prod.fst).getD .unionAll
        let (anchor, recursive) ← liftM ((commonTableRecursiveTerms written definition body).mapError
          (fun error => SourceIssue.value (.prepare (.commonTable error))))
        let index ← reserveCommonTableQuery definitionIndex
        let (body, _) ← copyCommonTableQuery catalog field initial inInitial env fixed written fuel (some definitionIndex) (some index)
          ((definitionIndex, .circular definition.name) :: active) activeViews anchor recursive none
        fillCommonTableQuery index { body with parent := copiedOwner }
        modify fun state => { state with definitionKinds := (index, .commonTable, none) :: state.definitionKinds }
        nameCommonTableCopy catalog field index definition initial env
        if !recursive.isEmpty then
          let (_, _, names) ← commonTableOutput catalog field index initial env
          let columns := definition.columns.getD (names.map Identifier.ofString)
          let mut copiedTerms : List (CompoundOperator × Nat) := []
          for original in recursive do
            let some term := written[original]? |
              throw (SourceIssue.value (.restriction [field, original] .subqueryHere))
            let termIndex ← reserveCommonTableQuery original
            let (term, _) ← copyCommonTableQuery catalog field initial inInitial env fixed written fuel (some original) (some termIndex)
              ((definitionIndex, .repeatedReference definition.name) :: active) activeViews term []
              (some (definition.name, columns))
            fillCommonTableQuery termIndex { term with parent := some index }
            copiedTerms := (recursiveOperator, termIndex) :: copiedTerms
          let completed : Syntax.Subquery := { body with compound := body.compound.map fun (compound : Syntax.Compound) =>
            { compound with rest := compound.rest ++ copiedTerms } }
          modify fun state => { state with
            queries := state.queries.set! index { completed with parent := copiedOwner }
            recursive := state.recursive ++ [(index, copiedTerms.map Prod.snd)] }
        return { mappedSource with query := some index, alias := some (source.alias.getD definition.name) }
    if let some compound := query.compound then
      for child in compound.terms.reverse do
        let _ ← copyChild child
    let source ← query.source.mapM (copySource [1])
    let joins ← (query.joins.zip mapped.joins).zipIdx.mapM fun ((original, mapped), position) => do
      return { mapped with source := ← copySource [2, position, 1] original.source }
    let mapped := { mapped with source, joins }
    let copies ← get
    let (_, scope) ← liftM (((resolveSourcesTraced catalog source joins 0
      (fun index => sourceExpansion catalog field copies.queries.toList copiedOwner index copies.columnNames initial (copies.environment env))
      (if let some index := copiedOwner then [field, index] else []) initial (copies.environment env)).mapError
        (copies.originalIssue field)).mapOccurrences (copies.originalOccurrence field))
    if let some issue := starIssue scope query.columns then
      throw (.value (issue.under (if let some index := owner then [field, index] else [])))
    for child in children do
      let _ ← copyChild child
    return (mapped, mapping)

/-! The statement boundary for per-use CTE and stored-view query expansion.
Ordinary table queries keep their syntax and indexed query identities. -/

/-- A statement's queries after per-use CTE and stored-view expansion. The syntax root retains
the statement's clauses; the mapping translates the direct query references of a write. -/
structure CommonTableExpansion where
  /-- The rewritten query clauses of a SELECT, or the empty root used for a write. -/
  query : Syntax.Subquery
  /-- The complete executable query list, original paths and explicit source names. -/
  copies : CommonTableCopies
  /-- Old and new indexes of the statement's ordinary direct subqueries. -/
  rootIndexes : List (Nat × Nat)

/-- Expand used WITH and view definitions for one statement. Unused definitions are not prepared;
duplicates and malformed parent links are checked before the used definitions are copied.
The caller's fast path keeps syntax without used views or WITH definitions unchanged. The names
that the copy decided are in the trace only when the expansion fails; when it works, the trace holds
the names that the used {lit}`WITH` definitions declare ({name}`CommonTableCopies.declarations`). -/
def expandCommonTablesTraced (catalog : Catalog) (field : Nat) (query : Syntax.Subquery)
    (written : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Traced SourceIssue CommonTableExpansion := do
  let expanded ← Traced.keepOnFailure (do
    checkCommonTableSyntax field written
    let ((query, rootIndexes), copies) ←
      (copyCommonTableQuery catalog field initial false env none written (querySourceDepth catalog written initial env) none none [] [] query [] none).run {}
    if copies.filled.length != copies.queries.size then throw (.value (.restriction [field] .subqueryHere))
    return { query, copies, rootIndexes : CommonTableExpansion })
  Traced.recordAll (expanded.copies.declarations field written)
  return expanded

/-- The statement's queries after expansion: {name}`expandCommonTablesTraced` without its trace. -/
def expandCommonTables (catalog : Catalog) (field : Nat) (query : Syntax.Subquery)
    (written : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Except SourceIssue CommonTableExpansion :=
  (expandCommonTablesTraced catalog field query written initial env).drop

/-- Keep ordinary query syntax unchanged, or expand its WITH definitions and used views.
The identity branch preserves the existing query indexes and needs no new copies. -/
def prepareQuerySourcesTraced (catalog : Catalog) (field : Nat) (query : Syntax.Subquery)
    (written : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Traced SourceIssue CommonTableExpansion :=
  if querySourceCopiesNeeded catalog query written initial env then expandCommonTablesTraced catalog field query written initial env else
    .ok {
      query
      rootIndexes := (List.range written.length).map fun index => (index, index)
      copies := { queries := written.toArray, origins := (List.range written.length).toArray } }

/-- The statement's queries after expansion: {name}`prepareQuerySourcesTraced` without its trace. -/
def prepareQuerySources (catalog : Catalog) (field : Nat) (query : Syntax.Subquery)
    (written : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Except SourceIssue CommonTableExpansion :=
  (prepareQuerySourcesTraced catalog field query written initial env).drop

end Belay.Sqlite.Model
