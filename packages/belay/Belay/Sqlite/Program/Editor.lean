import Belay.Sqlite.Program.StatementContexts
import Belay.Sqlite.Program.Names

set_option doc.verso true

namespace Belay.Sqlite

open Lean Elab Term Belay.Sqlite.Model

/-- What a caller knows about the database that a script starts on. Use the default value for
a database whose declaration and origins are unknown. -/
structure KnownDatabase where
  /-- The declaration that names the database term, shown in the hover. -/
  owner : Option Name := none
  /-- Where the {lit}`CREATE TABLE` of a table of the database at the start is written, when the
  caller knows it. A caller that knows no origin keeps the default. -/
  origin? : Identifier → Option DeclarationLocation := fun _ => none

open Lean Elab Term

/-- The model database literal in a database term: the first argument of {name}`Database.mk`,
which a {lit}`db!` term holds, without a wrapper of replay metadata. -/
def databaseLiteral? (database : Expr) : Option Expr :=
  match database.consumeMData.getAppFnArgs with
  | (``Database.mk, #[literal, _]) => some literal
  | _ => none

/-- The origins of the database that a term names: the term is a constant, or constants that
stand for each other ({lit}`def b := a`), whose value holds the literal that a {lit}`db!` recorded. A
term of any other form, and a declaration with a changed value, has none. The fuel bounds the
chain of constants; use {name}`aliasChainLimit`. -/
def originsOf (environment : Environment) : Nat → Expr → Option DatabaseOrigins
  | 0, _ => none
  | fuel + 1, database =>
    match database.consumeMData with
    | .const name _ =>
      let value? := (environment.find? name).bind (·.value?)
      match (tableOriginsExtension.getState environment).find? name with
      | some entry =>
        if (value?.bind databaseLiteral?).any (·.hash == entry.literalHash) then some entry else none
      | none => value?.bind (originsOf environment fuel)
    | _ => none

open Lean Elab Term Belay.Sqlite.Model

/-- What the editor knows about the database that a term names: the origins recorded for the
declaration that holds a {lit}`db!` term ({name}`originsOf`), and the declaration as the owner.
A term with no recorded origin, such as a computed database, keeps its constant as the owner and
gets no jump. -/
def KnownDatabase.ofTerm (environment : Lean.Environment) (term : Lean.Expr) : KnownDatabase :=
  match originsOf environment aliasChainLimit term with
  | some entry =>
    { owner := some entry.declaration,
      origin? := fun name => (entry.origins.find? (·.table == name.folded)).map (·.location) }
  | none => { owner := term.consumeMData.constName? }

/-! Where the {lit}`CREATE TABLE` of a table is written in the Lean source, so that a table name
in a later {lit}`sql!` can navigate to it. A {lit}`db!` term records the places in a surface
environment extension, keyed by the declaration that holds the term, outside the database value
and the script value. A later file reads the entries of its imports from the same extension.

A record applies to a database term only when the value of the declaration holds the literal
that {lit}`db!` built, compared by {name}`Lean.Expr.hash`. The proof argument is not compared,
because Lean may replace a nested proof by a lemma when it adds the declaration. So a declaration
that computes its database from the term, or from any other term, has no origin: the editor omits
the jump instead of guessing. -/

open Lean Elab Term Belay.Sqlite.Model Translation

/-- The declarations of MAIN tables that the script created and the starting
names of inherited tables. Only MAIN survives in an exported database. -/
structure OriginSources where
  /-- The MAIN tables that the script created, in script order. -/
  created : List TableSlot := []
  /-- The starting name of each changed MAIN table, newest first. -/
  original : List (List UInt8 × Option Identifier) := []

/-- The starting MAIN name, if the script has kept or renamed that table. -/
def originSource (sources : OriginSources) (name : Identifier) : Option Identifier :=
  (sources.original.lookup name.folded).getD (some name)

/-- Follow a change to MAIN in the prepared or executed script. A table
created from a query has its origin at the written target name.
A shadowing TEMP table, a failed statement and a conditional no-op leave
the identities of MAIN tables intact. A conditional creation never
supplies a new declaration site. -/
def stepOriginSources (bytes : ByteArray) (sources : OriginSources) (item : Located Syntax.Statement)
    (context : StatementContext) : OriginSources :=
  if !context.changesMain then sources else
  let slots := sources.created
  match item.value with
  | .createTable name _ _ _ conditional .. | .createTableAs name _ _ conditional .. =>
    let created := if conditional then slots else
      slots.filter (·.name.folded != name.folded) ++ (slotAt? bytes item.span [0] name (some Schemas.mainName)).toList
    { created, original := (name.folded, none) :: sources.original }
  | .dropTable name .. =>
    { created := slots.filter (·.name.folded != name.folded), original := (name.folded, none) :: sources.original }
  | .renameTable name newName _ =>
    let created := slots.filter (fun slot => slot.name.folded != name.folded && slot.name.folded != newName.folded) ++
      (slots.filter (·.name.folded == name.folded)).map fun slot => { slot with name := newName }
    { created, original := (newName.folded, originSource sources name) :: (name.folded, none) :: sources.original }
  | .rollback => { original := sources.original.map fun (name, _) => (name, none) }
  | .createIndex .. | .createView .. | .createTrigger .. | .dropIndex .. | .dropView ..
  | .dropTrigger .. | .addColumn .. | .renameColumn .. | .dropColumn ..
  | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma ..
  | .begin _ | .commit => sources

/-- MAIN creation sites retained by a database literal. Omit locations for
a script with rollback because it can undo any earlier rename or drop. -/
def createdTableSlots (bytes : ByteArray) (items : List (Located Syntax.Statement))
    (contexts : List StatementContext) : List TableSlot :=
  if items.any (fun item => item.value matches .rollback) then []
  else ((items.zip contexts).foldl (fun sources pair => stepOriginSources bytes sources pair.1 pair.2)
    ({} : OriginSources)).created

/-- Record the origins of the tables that a {lit}`db!` script leaves, for the declaration that
holds the term. A place enters the record only when the source maps its bytes exactly
({name}`SqlEditorSource.identifier?`) and the final catalog has the table. Nothing is recorded
outside a declaration, such as {lit}`#eval db! r"..."`. -/
def registerTableOrigins (source : SqlEditorSource) (items : List (Located Syntax.Statement))
    (contexts : List StatementContext) (catalog : Catalog) (database : Expr) : TermElabM Unit := do
  let some declaration ← getDeclName? | return
  let some literal := databaseLiteral? database | return
  let file ← getFileMap
  let module ← getMainModule
  let origins := (createdTableSlots source.text.toUTF8 items contexts).filterMap fun slot => do
    let _ ← catalog.findTable slot.name
    let identifier ← source.identifier? file slot.start slot.stop .anonymous
    let range ← identifier.getRange?
    some { table := slot.name.folded,
           location := { module, range := .ofStringPositions file range.start range.stop } : TableOrigin }
  modifyEnv fun environment =>
    tableOriginsExtension.addEntry environment { declaration, literalHash := literal.hash, origins := origins.toArray }

/-- Physical tables reached by the resolver. A CTE, a derived table
and an alias declaration have no table origin of their own. -/
def tracedTableSlots (catalogs : Schemas Catalog) (sites : List NameSite) : List TableSlot :=
  sites.flatMap fun site => site.occurrences.filterMap fun occurrence => do
    guard (occurrence.role == .tableReference)
    let .source reference := occurrence.result | none
    guard (reference.kind == .baseTable)
    let .current owner := reference.origin | none
    let schema ← catalogs.slotName owner
    let name ← occurrence.name
    return { name, start := site.start, stop := site.stop, schema := some schema }

/-- Look up a table and its rows in the selected schema. An origin in
the starting declaration applies only to a surviving MAIN table. -/
def slotInformation (known : KnownDatabase) (sources : OriginSources) (context : StatementContext)
    (slot : TableSlot) : Option (String × Option DeclarationLocation) := do
  let owner ← relationOwner context.catalogs slot.schema slot.name
  let catalog ← context.catalogs.get owner
  let (position, table) ← catalog.findTable slot.name
  let rows := (context.rows?.bind (·.get owner)).map fun rows => (rows.getD position []).length
  if owner == .main then
    let location := (originSource sources slot.name).bind known.origin?
    return (tableDescription known.owner slot.name table rows, location)
  let schema ← context.catalogs.slotName owner
  return (tableDescription (some (Name.mkSimple schema.text)) slot.name table rows, none)

/-- Emit the information of the names of the statements: the table names (part 2a) and the names
below them, which the name trace gives (part 2b). The statements and contexts pair by position; a
statement without a context gets nothing. A place whose bytes the source cannot map exactly gets
no hover and no edit ({name}`SqlEditorSource.identifier?`). -/
def emitSqlEditorInfo (source : SqlEditorSource) (items : List (Located Syntax.Statement))
    (known : KnownDatabase) (contexts : List StatementContext) : TermElabM Unit := do
  let file ← getFileMap
  let bytes := source.text.toUTF8
  let mut sources : OriginSources := {}
  for (item, context) in items.zip contexts do
    let sites := nameSites bytes item context.trace
    let slots := tracedTableSlots context.catalogs sites ++ ddlTableSlots bytes item context.catalogs
    for slot in slots.eraseDups do
      let name := toString slot.name
      if let some (description, location?) := slotInformation known sources context slot then
        if let some identifier := source.identifier? file slot.start slot.stop (Name.mkSimple name) then
          addSqlTableInfo identifier name description location?
    for site in sites do
      emitNameSite source file bytes context.catalogs site
    sources := stepOriginSources bytes sources item context

end Belay.Sqlite
