module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution -- shake: keep (Verso reference to runSqlFrom)
import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Connection state combines SQL state with the settings that affect statement execution. -/

namespace Belay.Sqlite.Model

/-- The state of a connection between two statements: the visible database, the snapshot of
an open transaction, a clock assignment and the counters ({name}`SqlStateData`), and the settings of
{lit}`PRAGMA foreign_keys` and {lit}`PRAGMA recursive_triggers`. For example,
{lit}`{ state := { database := {} } }` is an idle connection to the empty
database with both settings off. The script runner takes
its clock as an argument and does not read the clock assignment of the state; the laws of
{lit}`Dispatch.ScriptTraceLaws.lean` compare the run with {name}`runSqlFrom` on the state, which reads it. -/
structure ConnectionData (σ : Type) where
  /-- The database, the open transaction, the clock assignment (which the run carries without
  a change) and the counters (which each statement that writes changes). -/
  state : σ
  /-- Whether foreign keys are on; off by default, as in SQLite. -/
  foreignKeys : Bool := false
  /-- Whether recursive triggers are on; off by default, as in SQLite. -/
  recursiveTriggers : Bool := false

/-- A connection to one database. Use this for ordinary scripts. -/
abbrev Connection := ConnectionData SqlState

/-- A session also remembers the bindings of TEMP triggers. An absent
cache requests reconstruction in catalog order on the next preparation. -/
structure SchemaState extends SqlStateData (Schemas Database) where
  /-- Bindings survive shadow creation and are discarded on reload. -/
  triggers : Option TriggerBindings := none
  /-- Rolled-back DDL forces a schema reload even when a later edit
  restored the original catalog. A data-only rollback keeps the hash. -/
  schemaChanged : Bool := false

/-- A connection with a separate visible image for each open schema.
For example, the same table name can select different rows in MAIN and TEMP. -/
abbrev SchemaConnection := ConnectionData SchemaState

/-- The state of resolution for the next statement: the catalog of the visible database, the
catalog of the snapshot of an open transaction, and the settings. -/
def Connection.resolveState (connection : Connection) : ResolveState :=
  { catalog := connection.state.database.catalog, saved := connection.state.snapshot.map (·.catalog),
    foreignKeys := connection.foreignKeys, recursiveTriggers := connection.recursiveTriggers }

/-! Clock assignments map each statement position to the time value used during its evaluation. -/

/-- A clock assignment: the clock value that the statement at each zero-based position
sees, in SQLite's Julian-day milliseconds (what the VFS method {lit}`xCurrentTimeInt64`
returns). Use {lean}`(fun _ => 0 : Clock)` when no statement reads the clock. -/
abbrev Clock := Nat → Int

/-! A derived column migration adds a column, backfills it and registers its triggers. -/

/-- The CREATE TRIGGER statement without IF NOT EXISTS that registers a trigger, with the values bound to it. -/
def triggerStatement (trigger : (Identifier × CatalogTrigger) × List Value) : Syntax.Statement × List Value :=
  (.createTrigger trigger.1.1 false trigger.1.2.time trigger.1.2.event trigger.1.2.table trigger.1.2.condition
    trigger.1.2.body none (if trigger.1.2.temporary then some Schemas.tempName else none) trigger.1.2.targetSchema,
    trigger.2)

/-- The migration script: ADD COLUMN of a column definition, the backfill
{lit}`UPDATE t SET name = value` of the added column with no filter, and one CREATE TRIGGER statement for
each trigger, with the values bound to each statement. The trigger names and definitions are arbitrary;
registration executes no trigger body. -/
def derivedColumnScript (tableName : Identifier) (definition : Syntax.ColumnDefinition) (value : Syntax.Expr)
    (addValues updateValues : List Value) (triggers : List ((Identifier × CatalogTrigger) × List Value)) :
    List (Syntax.Statement × List Value) :=
  (.addColumn tableName definition, addValues) ::
    (.update tableName [(definition.name, value)] none [] [], updateValues) :: triggers.map triggerStatement

/-! Name resolution of a script. Each statement is resolved against the catalog
that the earlier statements leave when they succeed. BEGIN saves the catalog,
ROLLBACK restores it and COMMIT drops the saved copy. Resolution also follows the
setting of {lit}`PRAGMA foreign_keys`, which no ROLLBACK undoes, and gives each write the
foreign keys that it must check (ADR 0018, D4). A statement after a prepare
error is resolved as if that statement had no effect: SQLite never runs it, and a
model restriction there still refuses the script, which is conservative. -/

/-- Resolve the statements from a zero-based index and a state, in order. A restriction of a
statement gets the statement's index ({name}`NodeRestriction.at`). -/
def resolveFrom (context : ResolveContext) (index : Nat) (state : ResolveState) :
    List Syntax.Statement → Except Restriction (List Resolved.Statement × ResolveState)
  | [] => .ok ([], state)
  | statement :: rest =>
    match resolveStatement context state statement with
    | .error restriction => .error (restriction.at index)
    | .ok (resolved, next) => do
      let (later, final) ← resolveFrom context (index + 1) next rest
      return (resolved :: later, final)

/-- Resolve a script against a starting catalog, from index zero outside a
transaction, with foreign keys on when the profile turns them on. The result has one
resolved statement or prepare error for each
statement, and the catalog after all of them succeed; or the first model
restriction. -/
def resolve (context : ResolveContext) (catalog : Catalog) (script : List Syntax.Statement) :
    ResolveResult :=
  match resolveFrom context 0 (ResolveState.initial context.profile catalog) script with
  | .ok (statements, state) => .resolved statements state.catalog
  | .error restriction => .restricted restriction

/-! The resolution of a schema and a script. The schema statements describe a
starting catalog, as the schema text that SQLite keeps in {lit}`sqlite_schema`
does. The script statements then resolve against that catalog, as statements that
the execution semantics runs. -/

/-- A schema and a script with their resolution. The catalogs and the resolved
statements are results of {name}`resolve`; the profile and the statements are the
inputs. -/
structure ResolvedScript where
  /-- The execution profile. -/
  profile : Profile
  /-- The schema statements as written. -/
  schema : List Syntax.Statement
  /-- The catalog that the schema statements describe. -/
  startCatalog : Catalog
  /-- The script statements as written. -/
  script : List Syntax.Statement
  /-- The script statements after resolution against the starting catalog. -/
  resolved : List Resolved.Statement
  /-- The catalog after every script statement succeeds. -/
  nextCatalog : Catalog
  deriving Repr, BEq

/-- Whether two triggers of a schema may both fire for one write, so that their order matters:
the same folded table name, the same time and the same kind of event. -/
def CatalogTrigger.overlaps (first second : CatalogTrigger) : Bool :=
  first.table.sameName second.table && first.time == second.time && match first.event, second.event with
    | .insert, .insert | .delete, .delete | .update _, .update _ => true
    | .insert, .update _ | .insert, .delete | .update _, .insert | .update _, .delete | .delete, .insert
    | .delete, .update _ => false

/-- The first statement of a schema, from a starting index, that creates a trigger which
overlaps a trigger of an earlier statement ({name}`CatalogTrigger.overlaps`), as the
restriction {name}`RestrictionKind.schemaTriggerOrder`: a case record lists the schema in name
order, so the order in which SQLite runs the two is not known (ADR 0018, D5). -/
def schemaTriggerRestriction (index : Nat) (earlier : List CatalogTrigger) : List Syntax.Statement → Option Restriction
  | [] => none
  | statement :: rest => match statement with
    | .createTrigger _ _ time event table condition body .. =>
      let trigger : CatalogTrigger := { table, time, event, condition, body }
      if earlier.any trigger.overlaps then some { statement := index, path := [], kind := .schemaTriggerOrder }
      else schemaTriggerRestriction (index + 1) (earlier ++ [trigger]) rest
    | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView .. | .dropIndex .. | .dropTrigger .. | .begin _
    | .commit | .rollback | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma .. =>
      schemaTriggerRestriction (index + 1) earlier rest

/-- Resolve a schema to the catalog that it describes. The schema statements resolve in
description mode against the empty catalog; each must be CREATE TABLE, CREATE VIEW, CREATE INDEX or CREATE
TRIGGER and must prepare without an error. Two triggers that overlap in the schema are a
restriction ({name}`schemaTriggerRestriction`). The result is never
{name}`ScriptIssue.scriptRestricted`. -/
def resolveSchema (profile : Profile) (schema : List Syntax.Statement) : Except ScriptIssue Catalog :=
  match schemaStatementRestriction schema <|> schemaTriggerRestriction 0 [] schema with
  | some restriction => .error (.schemaRestricted restriction)
  | none =>
    match resolve { profile, mode := .description } [] schema with
    | .restricted restriction => .error (.schemaRestricted restriction)
    | .resolved described startCatalog =>
      match firstPrepareErrorFrom 0 described with
      | some (index, error) => .error (.schemaPrepareError index error)
      | none => .ok startCatalog

/-- Resolve a schema ({name}`resolveSchema`), then a script. The script statements resolve in
execution mode against the catalog of the schema; a prepare error there stays in the resolved
statements. -/
def resolveSchemaAndScript (profile : Profile) (schema script : List Syntax.Statement) :
    Except ScriptIssue ResolvedScript := do
  let startCatalog ← resolveSchema profile schema
  match resolve { profile, mode := .execution } startCatalog script with
  | .restricted restriction => .error (.scriptRestricted restriction)
  | .resolved resolved nextCatalog => .ok { profile, schema, startCatalog, script, resolved, nextCatalog }

/-! Script predicates distinguish schema changes, writes and modeled definitions. -/

/-- Every statement in the script is a column-list CREATE TABLE or ADD COLUMN. This is a syntax
guard, not a validity or success claim. The empty script satisfies it; CREATE
INDEX, transaction control, literal writes and prepare errors do not. Use it for
schema preservation laws. -/
def SchemaOnly (script : List Resolved.Statement) : Prop :=
  ∀ statement ∈ script, statement.kind = .definition

/-- No statement in the script is CREATE TABLE AS SELECT, INSERT (with or without {lit}`ON CONFLICT`, or with
cells that read the clock), UPDATE or DELETE, no DROP TABLE deletes rows for foreign keys, and
no query has a fallible call (a JSON call or
a function that can fail) in its expressions ({name}`Resolved.Query.expressions`,
{name}`Resolved.Expr.isFallibleCall` at any depth), a {lit}`json_each`
source or a {lit}`SUM` call. This is a syntax guard, not a success claim; the empty script
satisfies it.
Each statement:
* is not a write ({name}`Resolved.Statement.Kind.write`),
* if it is a DROP, checks no foreign keys, and
* if it is a query, has no subqueries, no {lit}`DISTINCT`, no fallible call, no
  {lit}`json_each` source, no compound terms ({name}`Resolved.Query.compound`) and no call of a
  counter function ({name}`Resolved.Statement.counterReads` is empty), and calls no {lit}`SUM`
  ({name}`Resolved.Query.sumFree`), the one aggregate call that can overflow. -/
def NoWrites (script : List Resolved.Statement) : Prop :=
  ∀ statement ∈ script, statement.kind ≠ .write ∧
    (∀ positions keys, statement = .drop positions keys → keys = none) ∧
    ∀ query subqueries, statement = .query query subqueries →
    subqueries = [] ∧ query.distinct = none ∧ query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true ∧
      query.sources.all (!·.source.isEach) = true ∧ query.compound = none ∧
      (Resolved.Statement.query query subqueries).counterReads = [] ∧ query.sumFree = true

/-- Each definition in the script is one that the model describes: each ADD COLUMN has a nonconstant
default ({name}`CatalogColumn.nonConstantDefault`) or a successful {name}`readDefaultValue` result,
and no statement is CREATE INDEX. Every CREATE TABLE and every other statement is
unrestricted; the empty script satisfies it. -/
def ModeledDefinitions (script : List Resolved.Statement) : Prop :=
  ∀ statement ∈ script, match statement with
    | .createTableAs .. | .createTable .. => True
    | .addColumn _ column _ => (column.nonConstantDefault || (readDefaultValue column).toOption.isSome) = true
    | .createIndex .. => False
    | .createView .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .drop .. => True
    | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. | .begin | .commit | .rollback | .prepareError _
    | .query .. | .setting .. => True

end Belay.Sqlite.Model
