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

/-- Whether the statement is {lit}`ROLLBACK`, which may undo any creation of a table. -/
def isRollback : Syntax.Statement → Bool
  | .rollback => true
  | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma _
  | .createTrigger .. | .dropTrigger .. => false

/-- The places after one more statement of a script: a {lit}`CREATE TABLE` replaces the place of
its name, a {lit}`CREATE TABLE IF NOT EXISTS` keeps the places (it may do nothing, and a place of
it could be wrong, so a table that it creates has no place), a {lit}`DROP TABLE` removes it, and {lit}`ALTER TABLE a RENAME TO b` moves the place of
{lit}`a` to the name {lit}`b` (the table that the script created keeps its {lit}`CREATE TABLE`) and
removes any place of {lit}`b`. Every other statement keeps the places, also {lit}`DROP COLUMN`, which does
not change the identity of the table. -/
def stepCreatedSlots (bytes : ByteArray) (slots : List TableSlot) (item : Located Syntax.Statement) :
    List TableSlot :=
  match item.value with
  | .createTable _ _ _ _ true => slots
  | .createTable name _ _ _ false =>
    slots.filter (·.name.folded != name.folded) ++ (slotAt? bytes item.span [0] name).toList
  | .dropTable name _ => slots.filter (·.name.folded != name.folded)
  | .renameTable name newName =>
    slots.filter (fun slot => slot.name.folded != name.folded && slot.name.folded != newName.folded) ++
      (slots.filter (·.name.folded == name.folded)).map fun slot => { slot with name := newName }
  | .createView .. | .createIndex .. | .addColumn .. | .renameColumn .. | .dropColumn .. | .dropView .. | .dropIndex .. | .begin _ | .commit
  | .rollback | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma _ | .createTrigger ..
  | .dropTrigger .. => slots

/-- Where the origin of each table name of a script comes from, as the script has changed the names
so far: the table of the database at the start whose origin applies, or none when the script created
the table. A name that no entry holds still names the table of the database at the start. The
newest entry comes first. -/
abbrev OriginSources := List (List UInt8 × Option Identifier)

/-- The table of the database at the start whose origin the name has: itself when no statement of the
script changed the name, another table after a rename, and none after a creation. -/
def originSource (sources : OriginSources) (name : Identifier) : Option Identifier :=
  match sources.lookup name.folded with
  | some source => source
  | none => some name

/-- The sources after one more statement of a script: a {lit}`CREATE TABLE` or {lit}`DROP TABLE` leaves the
name without an origin, because the table is then not the one that the database had at the start (also
{lit}`CREATE TABLE IF NOT EXISTS`, which may or may not create it), and
{lit}`ALTER TABLE a RENAME TO b` gives {lit}`b` the source of {lit}`a` and leaves {lit}`a` without one.
{lit}`ROLLBACK` may undo any of these changes, so it leaves every name that an earlier statement changed
without an origin; a name that no statement changed keeps its table. Every other statement keeps the
sources, also {lit}`DROP COLUMN`. -/
def stepOriginSources (sources : OriginSources) : Syntax.Statement → OriginSources
  | .createTable name .. | .dropTable name _ => (name.folded, none) :: sources
  | .renameTable name newName => (newName.folded, originSource sources name) :: (name.folded, none) :: sources
  | .rollback => sources.map fun (name, _) => (name, none)
  | .createView .. | .createIndex .. | .addColumn .. | .renameColumn .. | .dropColumn .. | .dropView .. | .dropIndex .. | .begin _ | .commit
  | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma _ | .createTrigger ..
  | .dropTrigger .. => sources

/-- The places of the {lit}`CREATE TABLE` statements that make the tables a script leaves, in the
order of the script ({name}`stepCreatedSlots`). A script with a {lit}`ROLLBACK` gives none
({name}`isRollback`). -/
def createdTableSlots (bytes : ByteArray) (items : List (Located Syntax.Statement)) : List TableSlot :=
  if items.any (isRollback ·.value) then [] else items.foldl (stepCreatedSlots bytes) []

/-- Record the origins of the tables that a {lit}`db!` script leaves, for the declaration that
holds the term. A place enters the record only when the source maps its bytes exactly
({name}`SqlEditorSource.identifier?`) and the final catalog has the table. Nothing is recorded
outside a declaration, such as {lit}`#eval db! r"..."`. -/
def registerTableOrigins (source : SqlEditorSource) (items : List (Located Syntax.Statement))
    (catalog : Catalog) (database : Expr) : TermElabM Unit := do
  let some declaration ← getDeclName? | return
  let some literal := databaseLiteral? database | return
  let file ← getFileMap
  let module ← getMainModule
  let origins := (createdTableSlots source.text.toUTF8 items).filterMap fun slot => do
    let _ ← catalog.findTable slot.name
    let identifier ← source.identifier? file slot.start slot.stop .anonymous
    let range ← identifier.getRange?
    some { table := slot.name.folded,
           location := { module, range := .ofStringPositions file range.start range.stop } : TableOrigin }
  modifyEnv fun environment =>
    tableOriginsExtension.addEntry environment { declaration, literalHash := literal.hash, origins := origins.toArray }

/-! The entry point that gives located SQL its editor information (the editor task, parts 2a and 2b). A
caller supplies the located statements, the mapping of the SQL bytes to the Lean source
({lit}`SqlEditorSource`), what it knows about the database ({lit}`KnownDatabase`) and the
context of each statement ({lit}`StatementContext`). The module resolves no name itself: it finds
the table names that the syntax fixes ({lit}`tableSlotsOf`), asks the catalog of the statement's
context, and emits one hover for each place. The names below the table level come from the name
trace of the resolver run that decides the statement ({lit}`nameSites`). {lit}`sql!` and later the SQL files and
documentation blocks call it. -/

/-- The hover text and the origin of the table at a place of a statement: nothing when the
context's catalog has no table of that name. The origin is the one of the table of the database at the
start that the name stands for after the earlier statements of the script ({name}`originSource`): it
moves with a rename and is dropped when an earlier statement created or dropped a table of the name,
because the table is then not the one that the database had at the start. -/
def slotInformation (known : KnownDatabase) (sources : OriginSources) (context : StatementContext)
    (slot : TableSlot) : Option (String × Option DeclarationLocation) := do
  let (position, table) ← context.state.catalog.findTable slot.name
  let rows := context.rows?.map fun rows => (rows.getD position []).length
  let location := (originSource sources slot.name).bind known.origin?
  pure (tableDescription known.owner slot.name table rows, location)

/-- The information of the names below the table level of one statement: the resolver runs on the
statement from the state of its context, and the name trace of that run supplies each place
({name}`resolveStatementTraced`, {name}`nameSites`). The trace also holds the names up to the one
that fails, so an unknown name gets its corrections. -/
def emitStatementNames (source : SqlEditorSource) (file : FileMap) (bytes : ByteArray)
    (item : Located Syntax.Statement) (context : StatementContext) : TermElabM Unit := do
  let (_, trace) := resolveStatementTraced runContext context.state item.value
  for site in nameSites bytes item trace do
    emitNameSite source file bytes context.state.catalog site

/-- Emit the information of the names of the statements: the table names (part 2a) and the names
below them, which the name trace gives (part 2b). The statements and contexts pair by position; a
statement without a context gets nothing. A place whose bytes the source cannot map exactly gets
no hover and no edit ({name}`SqlEditorSource.identifier?`). -/
def emitSqlEditorInfo (source : SqlEditorSource) (items : List (Located Syntax.Statement))
    (known : KnownDatabase) (contexts : List StatementContext) : TermElabM Unit := do
  let file ← getFileMap
  let bytes := source.text.toUTF8
  let mut sources : OriginSources := []
  for (item, context) in items.zip contexts do
    for slot in tableSlotsOf bytes item do
      let name := toString slot.name
      if let some (description, location?) := slotInformation known sources context slot then
        if let some identifier := source.identifier? file slot.start slot.stop (Name.mkSimple name) then
          addSqlTableInfo identifier name description location?
    emitStatementNames source file bytes item context
    sources := stepOriginSources sources item.value

end Belay.Sqlite
