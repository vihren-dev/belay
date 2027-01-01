module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Context
public import BelaySqliteDomain.Resolution.Scope.Errors
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.ReadEnvironment
public import BelaySqliteDomain.Resolution.Scope.Restrictions
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.JoinUsing
public import BelaySqliteDomain.Resolution.Select.QueryAffinity
public import BelaySqliteDomain.Resolution.Write.Assignments
public import BelaySqliteDomain.Values.Exec -- shake: keep
import BelaySqliteDomain.Resolution.Ddl.PragmaRows
import BelaySqliteDomain.Resolution.Select.Operands

public section

set_option doc.verso true

/-! Resolution of the table-valued functions of {lit}`FROM`: the {lit}`json_each` sources
(ADR 0012, amendment 5, slice 6d; ADR 0013, D5), with the reference and its columns, and its
arguments, which read the sources before it; and the table-valued pragmas
{lit}`pragma_table_info` and {lit}`pragma_foreign_key_list` (ADR 0019, D2). The paths follow {lit}`Syntax.Statement.select` as in
{lit}`Sources.lean`; in a source, child 2 is the list of its arguments. -/

namespace Belay.Sqlite.Model

/-- The columns of {lit}`json_each` in SQLite's order, without declared types: the eight
that {lit}`*` shows, then the hidden {lit}`json` and {lit}`root`. -/
def eachColumns : List CatalogColumn :=
  [name! "key", name! "value", name! "type", name! "atom", name! "id", name! "parent",
    name! "fullkey", name! "path", name! "json", name! "root"].map fun name => { name, declaredType := none }

/-- The positions of the hidden columns {lit}`json` and {lit}`root` in
{name}`eachColumns`. -/
def eachHidden : List Nat := [8, 9]

/-- The largest number of arguments of {lit}`json_each` that SQLite accepts: the JSON and
the path ({lit}`too many arguments on json_each() - max 2`). -/
def maximumEachArguments : Nat := 2

/-- The source of one {lit}`json_each` reference at {lit}`path` with its arguments as
written, or the issue of a form that the model does not describe: another function or no
argument ({name}`RestrictionKind.tableFunction`), and more than
{name}`maximumEachArguments` arguments, which SQLite refuses. Its name is the alias, else
{lit}`json_each`, as SQLite names it in messages; two of its columns are hidden. -/
def eachReference (path : List Nat) (reference : Syntax.TableReference) (arguments : List Syntax.Expr) :
    Except ValueIssue ScopeSource :=
  if !reference.table.isKeyword (bytes! "json_each") || arguments.isEmpty then
    .error (.restriction path .tableFunction)
  else if arguments.length > maximumEachArguments then .error (.prepare .tooManyEachArguments)
  else .ok { name := reference.alias.getD (name! "json_each"), columns := eachColumns, hidden := eachHidden,
             role := .tableFunction }

/-- Resolve the arguments of the {lit}`json_each` source at {lit}`index` of the scope, whose
reference is at {lit}`path`: each argument resolves over the whole scope, as SQLite does,
and then must read only the sources before it
({name}`RestrictionKind.laterSourceInArguments`). The first argument is the JSON and the
second, if any, the path. The names of the arguments are recorded. -/
def resolveEachArgumentsTraced (dqs : Bool) (scope : Scope) (index : Nat) (path : List Nat)
    (arguments : List Syntax.Expr) : Traced ValueIssue Resolved.Source := do
  let bound := scope.cellsBefore index
  let resolved ← resolveAllTraced (fun position argument => do
    let (resolved, _) ← (resolveOperandTraced dqs scope {} true argument).under (path ++ [2, position])
    if resolved.readsBelow bound then pure resolved
    else throw (.restriction (path ++ [2, position]) .laterSourceInArguments)) arguments
  match resolved with
  | json :: rest => pure (.each json rest.head?)
  | [] => throw (.restriction path .tableFunction)

/-- The source of the arguments of a {lit}`json_each` source: {name}`resolveEachArgumentsTraced`
without its trace. -/
def resolveEachArguments (dqs : Bool) (scope : Scope) (index : Nat) (path : List Nat)
    (arguments : List Syntax.Expr) : Except ValueIssue Resolved.Source :=
  (resolveEachArgumentsTraced dqs scope index path arguments).drop

/-- The source of a table-valued pragma with the column names and rows of its pragma: each row
with the hidden cells {lit}`arg`, the argument, and {lit}`schema`, NULL, whose names are the
restriction {lit}`table-function` ({name}`ScopeSource.arguments`). The cells have no declared
type, so they have no affinity and the binary collation. -/
def pragmaSource (reference : Syntax.TableReference) (argument : List UInt8) (names : List String)
    (rows : List (List Value)) : Resolved.PragmaRows × ScopeSource :=
  (.fixed (names.length + 2) (rows.map (· ++ [.text argument, .null])),
    { name := reference.alias.getD reference.table,
      columns := (names ++ ["arg", "schema"]).map fun name => { name := .ofString name, declaredType := none },
      hidden := [names.length, names.length + 1], arguments := [names.length, names.length + 1],
      role := .tableFunction })

/-- The source of a table-valued pragma at {lit}`path` with its arguments as written:
{lit}`pragma_table_info('t')` with the rows of {name}`Catalog.tableInfoRows` and
{lit}`pragma_foreign_key_list('t')` with those of {name}`Catalog.foreignKeyListRows`, each with
one text literal as its argument ({name}`pragmaSource`). Every other pragma function, another
form of argument, and a name of a table or view of the catalog are the restriction
{name}`RestrictionKind.tableFunction`; a name of SQLite's own tables that the catalog does not
have is {name}`RestrictionKind.systemTable`. A view argument to {lit}`table_info` requires
query expansion and gives {name}`RestrictionKind.subqueryHere`. -/
def pragmaReference (catalog : Catalog) (path : List Nat) (reference : Syntax.TableReference)
    (arguments : List Syntax.Expr) : Except ValueIssue (Resolved.PragmaRows × ScopeSource) :=
  if (catalog.findView reference.table).isSome then .error (.restriction path .tableFunction) else
  match arguments, catalog.findTable reference.table with
  | [.string argument], none =>
    if reference.table.isKeyword (bytes! "pragma_table_info") then
      match catalog.tableInfoRows ⟨argument⟩ with
      | some rows => .ok (pragmaSource reference argument tableInfoNames rows)
      | none => .error (.restriction path (if (catalog.findView ⟨argument⟩).isSome then .subqueryHere else .systemTable))
    else if reference.table.isKeyword (bytes! "pragma_foreign_key_list") then
      .ok (pragmaSource reference argument foreignKeyListNames (catalog.foreignKeyListRows ⟨argument⟩))
    else .error (.restriction path .tableFunction)
  | _, _ => .error (.restriction path .tableFunction)

/-! Resolution of the table of a table reference against the catalog, with the name trace. -/

/-- A table that the model does not read: the table of {lit}`path` is recorded as refused, and the
resolution fails with the restriction {lit}`kind`. -/
def refuseTable (path : List Nat) (table : Identifier) (kind : RestrictionKind) : Traced SourceIssue α := do
  Traced.record (tableOccurrence path table (.unreached .refused))
  throw (.value (.restriction path kind))

/-- The source of one table reference at {lit}`path`: the table's catalog position and the
source with its name (the alias, else the table name as declared, as SQLite names it in
messages), of kind {lit}`role`, which is {name}`SourceKind.baseTable` unless the catalog is the
catalog of the initial database. {lit}`index` is the position of the source in its {lit}`FROM`. A missing
table is SQLite's {lit}`no such table: %s` and lists the tables and views of the catalog as
candidates; one of SQLite's own tables is a model restriction, as in a
query of one table, and so is a name of an eponymous table-valued function
({name}`eponymousName`), which SQLite reads without arguments. A view requires indexed
query expansion and is {name}`RestrictionKind.subqueryHere` at this physical-table boundary.
The table is recorded where the resolver looks it up. -/
def resolveTableReferenceTraced (catalog : Catalog) (path : List Nat) (reference : Syntax.TableReference)
    (index : Nat := 0) (role : SourceKind := .baseTable)
    (schema : SchemaId := .main) (schemaName : Identifier := Schemas.mainName) : Traced SourceIssue (Nat × ScopeSource) :=
  match catalog.findTable reference.table with
  | some (position, table) =>
    let declared := (catalog[position]?.map (·.name)).getD reference.table
    let source : ScopeSource :=
      { name := reference.alias.getD declared, columns := table.columns, hasRowid := !table.withoutRowid,
        schema, schemaName, initial := role == .initialTable,
        role := role, catalogPosition := some position, aliased := reference.alias.isSome }
    do
      Traced.record (tableOccurrence path reference.table (.source (source.reference index)))
      pure (position, source)
  | none =>
    if (catalog.findView reference.table).isSome then refuseTable path reference.table .subqueryHere
    else if reservedName reference.table && !reference.table.sameName (name! "sqlite_sequence") then refuseTable path reference.table .systemTable
    else if eponymousName reference.table then refuseTable path reference.table .tableFunction
    else do
      Traced.record (tableOccurrence path reference.table (.missing .error
        (catalog.referenceCandidates (if role == .initialTable then .initial schema else .current schema))))
      throw (.noSuchTable reference.table)

/-- The source of one table reference at {lit}`path`: {name}`resolveTableReferenceTraced` without its
trace. -/
def resolveTableReference (catalog : Catalog) (path : List Nat) (reference : Syntax.TableReference) :
    Except SourceIssue (Nat × ScopeSource) :=
  (resolveTableReferenceTraced catalog path reference).drop

/-! The reference to a source in {lit}`FROM`, resolved with the name trace (ADR 0013, D5): a table, a
{lit}`json_each` source, a table-valued pragma, or an indexed query. The paths follow
{lit}`Syntax.Statement.select`: child 1 is the first source and child 2 the joins; in a join,
child 1 is its source. -/

/-- A source of {lit}`FROM` whose reference is resolved: a table at its catalog position, or at its position
in the catalog of the initial database, {lit}`json_each` with the path of its reference and its arguments as written, which
resolve after the scope is complete ({name}`resolveEachArguments`), or the rows of a
table-valued pragma ({name}`pragmaReference`), or an indexed SELECT with its output width. -/
inductive SourceItem where
  /-- A table at its position in the catalog. -/
  | table (position : Nat)
  /-- A table at its position in the catalog of the initial database ({lit}`before.t`). -/
  | initialTable (position : Nat)
  /-- A {lit}`json_each` source: the path of its reference and its arguments. -/
  | each (path : List Nat) (arguments : List Syntax.Expr)
  /-- A table-valued pragma with its rows. -/
  | pragma (rows : Resolved.PragmaRows)
  /-- An indexed query with the width of its output rows. -/
  | subquery (index width : Nat)

/-- A source of {lit}`FROM` before its expressions resolve: the source, the kind of its
join with the sources before it, and its condition. -/
structure PendingSource where
  /-- The table, function, pragma or indexed SELECT source. -/
  item : SourceItem
  /-- The kind of the join; an inner join for the first source. -/
  kind : Resolved.JoinKind
  /-- The condition of the join; none for the first source. -/
  condition : JoinCondition

/-- The extra catalog names that exist only in TEMP. SQLite also accepts
{lit}`temp.sqlite_master` and {lit}`temp.sqlite_schema` for that catalog. -/
def tempCatalogName (name : Identifier) : Bool :=
  name.sameName (name! "sqlite_temp_master") || name.sameName (name! "sqlite_temp_schema")

/-- Resolve a current scan in its own catalog. The trace and scope retain
the local position. Only the scan receives a positional operand. -/
def resolveCurrentScan (env : ReadEnvironment) (catalog : Catalog) (path : List Nat)
    (reference : Syntax.TableReference) (index : Nat) : Traced SourceIssue (SourceItem × ScopeSource) := do
  let some (slot, owner) := env.lookup catalog reference |
    throw (initialIssue reference (.noSuchTable reference.table))
  if reference.schema.isSome && slot != .temp && tempCatalogName reference.table then
    throw (initialIssue reference (.noSuchTable reference.table))
  let (position, source) ← (resolveTableReferenceTraced owner path reference index .baseTable slot
    (env.name slot)).mapError (initialIssue reference)
  let some operand := env.operand slot position | throw (.value (.restriction path .currentSchema))
  return (.table operand, source)

/-- The item and the source in scope of the reference at {lit}`path`: a table
({name}`resolveTableReference`), a table-valued pragma, whose name starts with
{lit}`pragma_` ({name}`pragmaReference`), {lit}`json_each` ({name}`eachReference`), or an indexed
query from {lit}`queries`. Use the default callback when no indexed queries are available.
The {lit}`prefix_` locates local restrictions; query callback failures already have their paths.
A view used with function arguments reports SQLite's not-a-function error
before its body is expanded.

A reference with the schema name {lit}`before` ({name}`Syntax.TableReference.readsInitial`) resolves
in the optional catalog {lit}`initial` of the initial database, as an {name}`SourceItem.initialTable` whose
source is marked {name}`ScopeSource.initial`, and a missing table is SQLite's {lit}`no such table: before.t`.
Without that catalog or with a function call, it is {name}`RestrictionKind.initialDatabase`.
A current qualifier needs a connection read environment. An indexed query expanded from a
view of the initial database keeps the mark.
The table, alias and schema of the reference are recorded at their parts of {lit}`path`: schema
first, then the table, then the alias. A source that a view, a {lit}`WITH` definition or a derived table
expanded to has the table as written (none for a derived table) and its alias; {lit}`index` is the
position of the source in its {lit}`FROM`. -/
def resolveReferenceTraced (catalog : Catalog) (path : List Nat) (reference : Syntax.TableReference)
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) (initial : Option Catalog := none) (index : Nat := 0)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue (SourceItem × ScopeSource) :=
  match reference.query with
  | some queryIndex => do
    if reference.arguments.isSome then throw (.value (.restriction (prefix_ ++ path) .subqueryHere))
    Traced.recordAll (reference.schemaOccurrences (prefix_ ++ path))
    let source := env.expanded queryIndex (← Traced.lift (queries queryIndex))
    let expanded : ScopeSource :=
      { source with
        name := reference.alias.getD (name! "")
        qualified := reference.alias.isSome
        queryIndex := some queryIndex
        initial := reference.readsInitial
        hasRowid := false }
    Traced.recordAll (reference.expandedOccurrences (prefix_ ++ path) (expanded.reference index))
    pure (.subquery queryIndex source.columns.length, expanded)
  | none => Traced.under prefix_ (do
    Traced.recordAll (reference.schemaOccurrences path)
    let resolved ← if env.catalogs.isSome && reference.arguments.isNone &&
        !reference.readsInitial then
      resolveCurrentScan env catalog path reference index
    else (match reference.schema, reference.arguments with
      | some _, none => match initial with
        | some initialCatalog =>
          if reference.readsInitial then
            Traced.map (fun ((position, source) : Nat × ScopeSource) =>
              (SourceItem.initialTable position, { source with initial := true }))
              ((resolveTableReferenceTraced initialCatalog path reference index .initialTable).mapError
                (initialIssue reference))
          else throw (.value (.restriction path .currentSchema))
        | none => throw (.value (.restriction path (if reference.readsInitial then .initialDatabase else .currentSchema)))
      | none, none => do
        let (position, source) ← resolveTableReferenceTraced catalog path reference index
        pure (SourceItem.table position, source)
      | schema, some arguments => do
        if schema.isSome && (reference.readsInitial || env.catalogs.isNone) then
          throw (.value (.restriction path .initialDatabase))
        let some (_, owner) := env.lookup catalog reference |
          throw (initialIssue reference (.noSuchTable reference.table))
        if (owner.findView reference.table).isSome then throw (.value (.prepare (.view (.functionCall reference.table))))
        else if (bytes! "pragma_").isPrefixOf reference.table.folded then do
          let sourceCatalog := match arguments, env.catalogs with
            | [.string name], some catalogs =>
              let slot := (relationOwner catalogs none ⟨name⟩).getD .main
              (catalogs.get slot).getD catalog
            | _, _ => catalog
          if (owner.findTable reference.table).isSome then throw (.value (.restriction path .tableFunction))
          let (rows, source) ← Traced.lift ((pragmaReference sourceCatalog path reference arguments).mapError .value)
          pure (SourceItem.pragma rows, source)
        else do
          let source ← Traced.lift ((eachReference path reference arguments).mapError .value)
          pure (SourceItem.each path arguments, source) : Traced SourceIssue (SourceItem × ScopeSource))
    Traced.recordAll (reference.alias.toList.map (aliasOccurrence path))
    pure resolved)

/-- The item and the source in scope of the reference at {lit}`path`: {name}`resolveReferenceTraced`
without its trace. -/
def resolveReference (catalog : Catalog) (path : List Nat) (reference : Syntax.TableReference)
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) (initial : Option Catalog := none) : Except SourceIssue (SourceItem × ScopeSource) :=
  (resolveReferenceTraced catalog path reference queries prefix_ initial).drop

/-! Resolution of the {lit}`FROM` of a {lit}`SELECT` (ADR 0012, amendment 2): the tables
and their names, the joins, and their {lit}`ON` conditions. The paths follow
{lit}`Syntax.Statement.select`: child 1 is the first table and child 2 the joins; in a
join, child 0 is its operator, child 1 its table, child 2 its {lit}`ON` condition and
child 3 its {lit}`USING` list. -/

/-- The columns of {lit}`source.*` ({name}`Scope.starColumns?`) with their expansions
({name}`Scope.starOperand`), as operands with their affinities, and their names, or SQLite's
{lit}`no such table: source` when no source has the name. The qualifier is recorded at the node of
the qualifier ({name}`Scope.starQualifierOccurrence`). -/
def sourceStarColumnsTraced (scope : Scope) (source : Identifier) :
    Traced ValueIssue (List (Operand × String)) := do
  Traced.record (scope.starQualifierOccurrence source)
  match scope.starColumns? source with
  | some columns => Traced.lift (columns.mapM fun (position, column) => (·, column.name.text) <$> scope.starOperand position column)
  | none => throw (.prepare (.noSuchSource source))

/-- The columns of {lit}`source.*` with their names: {name}`sourceStarColumnsTraced` without its
trace. -/
def sourceStarColumns (scope : Scope) (source : Identifier) : Except ValueIssue (List (Operand × String)) :=
  (sourceStarColumnsTraced scope source).drop

/-- The number of tables in a join that SQLite accepts ({lit}`SQLITE_MAX_SRCLIST`). -/
def maximumJoinTables : Nat := 64

/-- The flags that the keywords of a join operator set, as SQLite's {lit}`sqlite3JoinType`
gives them: {lit}`NATURAL`, {lit}`LEFT`, {lit}`RIGHT`, {lit}`OUTER` and {lit}`INNER`
({lit}`CROSS` is an inner join), and whether a word is none of these. -/
structure JoinFlags where
  /-- {lit}`NATURAL`. -/
  natural : Bool := false
  /-- {lit}`LEFT` or {lit}`FULL`. -/
  left : Bool := false
  /-- {lit}`RIGHT` or {lit}`FULL`. -/
  right : Bool := false
  /-- {lit}`OUTER`, {lit}`LEFT`, {lit}`RIGHT` or {lit}`FULL`. -/
  outer : Bool := false
  /-- {lit}`INNER` or {lit}`CROSS`. -/
  inner : Bool := false
  /-- A word that is not a join keyword. -/
  error : Bool := false

/-- The flags after one more keyword, compared without ASCII case. -/
def JoinFlags.add (flags : JoinFlags) (word : String) : JoinFlags :=
  match normalizeIdentifier word with
  | "natural" => { flags with natural := true }
  | "left" => { flags with left := true, outer := true }
  | "outer" => { flags with outer := true }
  | "right" => { flags with right := true, outer := true }
  | "full" => { flags with left := true, right := true, outer := true }
  | "inner" | "cross" => { flags with inner := true }
  | _ => { flags with error := true }

/-- The kind of a join operator and whether it has {lit}`NATURAL`, from its keywords as
written, as SQLite's {lit}`sqlite3JoinType` reads them: the words in any order, also
repeated, so {lean}`joinOperator ["OUTER", "LEFT"]` is a left join without {lit}`NATURAL`
(checked natively). None for the forms SQLite refuses with {lit}`unknown join type`: a word
that is not a join keyword, {lit}`INNER` or {lit}`CROSS` with {lit}`OUTER`, and {lit}`OUTER`
alone. -/
def joinOperator (words : List String) : Option (Resolved.JoinKind × Bool) :=
  let flags := words.foldl JoinFlags.add {}
  if flags.error || (flags.inner && flags.outer) || (flags.outer && !flags.left && !flags.right) then none
  else
    let kind : Resolved.JoinKind :=
      if flags.left && flags.right then .full else if flags.left then .left else if flags.right then .right
      else .inner
    some (kind, flags.natural)

/-- Whether a parsed join operator is a right or full join. -/
def rightOrFull : Option (Resolved.JoinKind × Bool) → Bool
  | some (.right, _) | some (.full, _) => true
  | some (.inner, _) | some (.left, _) | none => false

/-- The joined sources of the joins in order, each with its parsed operator
({name}`joinOperator`), with their merged columns and merge rules, and the kind and
condition of each join ({name}`mergeJoin`), after the sources of {lit}`left`;
{lit}`coalesced` says whether the {lit}`FROM` has a right or full join; {lit}`item` is the
position of the first join. An operator that SQLite refuses is a model restriction, checked
before the join's {lit}`USING` and {lit}`NATURAL` errors. -/
def mergeJoinsTraced (coalesced : Bool) (left : Scope) (item : Nat) :
    List (Syntax.Join × Option (Resolved.JoinKind × Bool) × ScopeSource) →
      Traced ValueIssue (Scope × List (Resolved.JoinKind × JoinCondition))
  | [] => pure (left, [])
  | (join, operator, right) :: rest => do
    let some (kind, natural) := operator | throw (.restriction [2, item, 0] .joinOperator)
    let (merged, condition) ← mergeJoinTraced left right natural coalesced kind.mergeRule item join
    let (scope, conditions) ← mergeJoinsTraced coalesced (left ++ [merged]) (item + 1) rest
    pure (scope, (kind, condition) :: conditions)

/-- The joined sources of the joins in order: {name}`mergeJoinsTraced` without its trace. -/
def mergeJoins (coalesced : Bool) (left : Scope) (item : Nat)
    (joins : List (Syntax.Join × Option (Resolved.JoinKind × Bool) × ScopeSource)) :
    Except ValueIssue (Scope × List (Resolved.JoinKind × JoinCondition)) :=
  (mergeJoinsTraced coalesced left item joins).drop

/-- Resolve the condition of the source at {lit}`index` of the scope: a merged condition is
resolved already; a written one resolves over the whole scope, as SQLite does, and then
must read only the sources up to this one, which the model evaluates while it joins
({name}`RestrictionKind.laterTableInOn`). The names of a written condition are recorded. -/
def resolveJoinConditionTraced (dqs : Bool) (scope : Scope) (index : Nat) :
    JoinCondition → Traced ValueIssue (Option Resolved.Expr)
  | .none => pure none
  | .merged condition => pure (some condition)
  | .written path term => do
    let resolved ← Traced.condition path (resolveOperandTraced dqs scope {} true term)
    let bound := scope.cellsBefore (index + 1)
    if resolved.readsBelow bound then pure (some resolved)
    else throw (.restriction path .laterTableInOn)

/-- The condition of the source at {lit}`index` of the scope: {name}`resolveJoinConditionTraced`
without its trace. -/
def resolveJoinCondition (dqs : Bool) (scope : Scope) (index : Nat) (condition : JoinCondition) :
    Except ValueIssue (Option Resolved.Expr) :=
  (resolveJoinConditionTraced dqs scope index condition).drop

/-! Resolution of the sources of {lit}`FROM` in written order (ADR 0013, D5): tables,
{lit}`json_each` sources and table-valued pragmas in any order, each joined to the sources before it. As in
SQLite, every reference resolves before the forms of the joins, and the {lit}`ON`
conditions and the {lit}`json_each` arguments resolve after {lit}`WHERE`
({lit}`resolveSelect`). The paths follow {lit}`Syntax.Statement.select`: child 1 is the
first source and child 2 the joins; in a join, child 0 is its operator and child 1 its
source. -/

/-- Whether the model refuses the join at {lit}`item` for a {lit}`json_each` source
({name}`RestrictionKind.functionJoin`): its source is {lit}`json_each` as the right operand
of a right or full join, or with {lit}`USING` or {lit}`NATURAL`; or it is {lit}`NATURAL` and
an earlier source is {lit}`json_each` ({lit}`afterFunction`), whose hidden columns SQLite
skips. An operator that SQLite refuses is left to {name}`mergeJoins`. -/
def functionJoinChecked (afterFunction : Bool) (item : Nat) (join : Syntax.Join)
    (operator : Option (Resolved.JoinKind × Bool)) : Except ValueIssue Unit :=
  let natural := operator.any (·.2)
  if join.source.arguments.isSome && (rightOrFull operator || join.usingColumns.isSome || natural)
      || afterFunction && natural then
    .error (.restriction [2, item, 0] .functionJoin)
  else .ok ()

/-- Place resolved source columns and merge joins in written order. The first
source starts at {lit}`start` after any outer cells. Supply the operators and
the resolved sources of the remaining joins in the same order as the syntax. -/
def placeSourcesTraced (firstItem : SourceItem) (firstSource : ScopeSource) (joins : List Syntax.Join)
    (operators : List (Option (Resolved.JoinKind × Bool))) (joined : List (SourceItem × ScopeSource))
    (start : Nat) (prefix_ : List Nat) : Traced SourceIssue (List PendingSource × Scope) := do
  let placed := Scope.place (firstSource :: joined.map Prod.snd) start
  let (scope, conditions) ← ((mergeJoinsTraced (operators.any rightOrFull) (placed.take 1) 0
    (joins.zip (operators.zip (placed.drop 1)))).underTrace prefix_).mapError (SourceIssue.value ∘ ValueIssue.under prefix_)
  let first : PendingSource := { item := firstItem, kind := .inner, condition := .none }
  pure (first :: ((joined.map Prod.fst).zip conditions).map fun (item, kind, condition) => { item, kind, condition },
    scope)

/-- Resolve the sources of {lit}`FROM` in written order: the pending sources and the scope
of all of them. More than {name}`maximumJoinTables` sources is SQLite's
{lit}`at most 64 tables in a join`; then each reference resolves in order
({name}`resolveReference`, {name}`functionJoinChecked`); then each join in order ({name}`mergeJoins`), whose
generated conditions coalesce the left columns when any join is a right or full join. No
{lit}`FROM` gives no source and the empty scope. The first cell is at {lit}`start`: 0 for a
statement's query, after the outer cells for a subquery. Indexed queries obtain their columns
from {lit}`queries`; {lit}`prefix_` locates this query's source restrictions in the statement;
{lit}`initial` is the catalog of the initial database of a two-state query, or none. The occurrences are
those of {name}`resolveReferenceTraced` and the names of {lit}`USING`; the source at position {lit}`k` of
the {lit}`FROM` list has index {lit}`k`. -/
def resolveSourcesTraced (catalog : Catalog) (source : Option Syntax.TableReference) (joins : List Syntax.Join)
    (start : Nat := 0)
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue (List PendingSource × Scope) := do
  let some source := source | pure ([], [])
  if joins.length + 1 > maximumJoinTables then throw (.value (.prepare .tooManyTables))
  let (firstItem, firstSource) ← resolveReferenceTraced catalog [1] source queries prefix_ initial 0 env
  let operators := joins.map (joinOperator ·.operator)
  let joined ← resolveAllTraced (fun item ((join : Syntax.Join), operator) => do
    let resolved ← resolveReferenceTraced catalog [2, item, 1] join.source queries prefix_ initial (item + 1) env
    let earlier := source :: (joins.take item).map (·.source)
    Traced.lift ((functionJoinChecked (earlier.any (·.arguments.isSome)) item join operator).mapError
      (SourceIssue.value ∘ ValueIssue.under prefix_))
    pure resolved) (joins.zip operators)
  placeSourcesTraced firstItem firstSource joins operators joined start prefix_

/-- The pending sources and the scope of the sources of {lit}`FROM`:
{name}`resolveSourcesTraced` without its trace. -/
def resolveSources (catalog : Catalog) (source : Option Syntax.TableReference) (joins : List Syntax.Join)
    (start : Nat := 0)
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Except SourceIssue (List PendingSource × Scope) :=
  (resolveSourcesTraced catalog source joins start queries prefix_ initial env).drop

/-- Resolve the expressions of the pending sources over the complete scope: first every
{lit}`ON` condition in order ({name}`resolveJoinConditionTraced`), then the arguments of every
{lit}`json_each` source in order ({name}`resolveEachArgumentsTraced`), as SQLite resolves them
after {lit}`WHERE`. The names of the expressions are recorded. -/
def resolvePendingSourcesTraced (dqs : Bool) (scope : Scope) (sources : List PendingSource) :
    Traced ValueIssue (List Resolved.QuerySource) := do
  let conditions ← resolveAllTraced (fun index (source : PendingSource) => resolveJoinConditionTraced dqs scope index source.condition)
    sources
  resolveAllTraced (fun index ((source : PendingSource), condition) => do
    let resolved ← match source.item with
      | .table position => pure (Resolved.Source.table position)
      | .initialTable position => pure (Resolved.Source.initialTable position)
      | .each path arguments => resolveEachArgumentsTraced dqs scope index path arguments
      | .pragma rows => pure (Resolved.Source.pragma rows)
      | .subquery index width => pure (Resolved.Source.subquery index width)
    pure { kind := source.kind, source := resolved, condition }) (sources.zip conditions)

/-- The resolved sources of the pending sources: {name}`resolvePendingSourcesTraced` without its
trace. -/
def resolvePendingSources (dqs : Bool) (scope : Scope) (sources : List PendingSource) :
    Except ValueIssue (List Resolved.QuerySource) :=
  (resolvePendingSourcesTraced dqs scope sources).drop

/-! The stage of a write that reads the sources of its subqueries, with the name trace. -/

/-- Run a stage of a write that fails with a source issue, then the stage that its value selects. A
missing table or a prepare error ends the resolution as a prepare error that keeps the catalog, and a
restriction as a model restriction. The paths of the occurrences and of the restrictions of the stage are
those of the statement already. -/
def Traced.sourceStage (catalog : Catalog) (step : Traced SourceIssue α) (next : α → TracedResolution) :
    TracedResolution :=
  match step.drop with
  | .error (.noSuchTable name) => ⟨prepareError catalog (.noSuchTable name), step.trace, step.log⟩
  | .error (.value issue) => ⟨issueResolution catalog [] issue, step.trace, step.log⟩
  | .ok value => ⟨(next value).drop, step.trace ++ (next value).trace, .append step.log (next value).log⟩

end Belay.Sqlite.Model
