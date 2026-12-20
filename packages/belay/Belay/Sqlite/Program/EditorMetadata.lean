import Belay.Sqlite.Syntax.Literals
import Lean.Data.EditDistance
import Lean.Meta.Tactic.TryThis

set_option doc.verso true

/-! The words that a correction never writes without quotes (the editor task, part 2b). -/

namespace Belay.Sqlite

/-- The keywords of SQLite 3.51 in lowercase. A name that is one of them, or that SQLite reads
as a literal ({lit}`current_date`), is written in double quotes by a correction, because a bare
keyword changes the statement or makes the parser refuse it. The list is larger than needed:
SQLite reads some of these words as names in some places, and a quoted name is always valid. -/
def sqliteKeywords : List String :=
  ["abort", "action", "add", "after", "all", "alter", "always", "analyze", "and", "as", "asc", "attach",
    "autoincrement", "before", "begin", "between", "by", "cascade", "case", "cast", "check", "collate",
    "column", "commit", "conflict", "constraint", "create", "cross", "current", "current_date",
    "current_time", "current_timestamp", "database", "default", "deferrable", "deferred", "delete",
    "desc", "detach", "distinct", "do", "drop", "each", "else", "end", "escape", "except", "exclude",
    "exclusive", "exists", "explain", "fail", "false", "filter", "first", "following", "for", "foreign",
    "from", "full", "generated", "glob", "group", "groups", "having", "if", "ignore", "immediate", "in",
    "index", "indexed", "initially", "inner", "insert", "instead", "intersect", "into", "is", "isnull",
    "join", "key", "last", "left", "like", "limit", "match", "materialized", "natural", "no", "not",
    "nothing", "notnull", "null", "nulls", "of", "offset", "on", "or", "order", "others", "outer", "over",
    "partition", "plan", "pragma", "preceding", "primary", "query", "raise", "range", "recursive",
    "references", "regexp", "reindex", "release", "rename", "replace", "restrict", "returning", "right",
    "rollback", "row", "rows", "savepoint", "select", "set", "table", "temp", "temporary", "then", "ties",
    "to", "transaction", "trigger", "true", "unbounded", "union", "unique", "update", "using", "vacuum",
    "values", "view", "virtual", "when", "where", "window", "with", "without"]

/-! Map SQL byte ranges to original Lean source so editor requests identify the SQL occurrence.
File and documentation callers can supply the same explicit mapping boundary. -/

open Lean

/-- SQL text with a mapping from its UTF-8 byte ranges to the current Lean document.
File and documentation callers can supply their own mapping. Return {lean}`none` when an
occurrence has no exact source range; editor information must not guess a location. -/
structure SqlEditorSource where
  /-- The decoded SQL that the translator read. -/
  text : String
  /-- Map a nonempty SQL byte range to the corresponding original source range, or
  {lean}`none` if the bytes cannot be mapped exactly. -/
  range? : Nat → Nat → Option Syntax.Range
  /-- Whether a replacement text for a nonempty SQL byte range can be written in its place without
  changing how Lean reads the literal around it. An edit that the host cannot take is not offered. -/
  accepts : Nat → Nat → String → Bool
  /-- Where a diagnostic goes when it has no exactly mapped range, such as the string literal that
  holds an escaped SQL text. The default {lean}`Syntax.missing` has no position, so such a diagnostic
  is not shown. -/
  fallback : Syntax := Syntax.missing

/-- Map a raw or unescaped ordinary SQL literal. Escaped literals have no exact token map;
their existing diagnostics still use the whole-literal fallback of {name}`textRange`. -/
def SqlEditorSource.literal (literal : Syntax) (text : String) : SqlEditorSource :=
  { text, fallback := literal,
    accepts := replacementKeepsLiteral (literal.getArg 0).getAtomVal text,
    range? := fun start stop => do
      if start >= stop || stop > text.utf8ByteSize then none else do
        let position ← literal.getPos?
        let _ ← literal.isStrLit?
        let opening ← openingSize (literal.getArg 0).getAtomVal text
        return { start := ⟨position.byteIdx + opening + start⟩,
                 stop := ⟨position.byteIdx + opening + stop⟩ } }

/-- An original-source identifier for an exactly mapped SQL occurrence. The bytes must agree
with the current document before Lean can hover or color the token. The Lean identifier name
may differ from its SQL spelling, as {lit}`$value` denotes the Lean name {lit}`value`. -/
def SqlEditorSource.identifier? (source : SqlEditorSource) (file : FileMap)
    (start stop : Nat) (name : Name) : Option Syntax := do
  if start >= stop || stop > source.text.utf8ByteSize then none else do
    let range ← source.range? start stop
    if range.start >= range.stop || range.stop.byteIdx > file.source.utf8ByteSize then none else do
      let token : Substring.Raw := ⟨file.source, range.start, range.stop⟩
      let sqlToken : Substring.Raw := ⟨source.text, ⟨start⟩, ⟨stop⟩⟩
      if token.toString != sqlToken.toString then none else
        let leading : Substring.Raw := ⟨file.source, range.start, range.start⟩
        let trailing : Substring.Raw := ⟨file.source, range.stop, range.stop⟩
        some (.ident (.original leading range.start trailing range.stop) token name [])

/-- Where to show a warning for a SQL range: the exactly mapped identifier, else the fallback of
the source ({name}`SqlEditorSource.fallback`), else nowhere. The fallback covers the whole literal,
so use it for a warning and never for an edit. -/
def SqlEditorSource.warningRef? (source : SqlEditorSource) (file : FileMap) (start stop : Nat) : Option Syntax :=
  match source.identifier? file start stop Name.anonymous with
  | some identifier => some identifier
  | none => if source.fallback.getPos?.isSome then some source.fallback else none

/-! The places of a statement where the syntax names a table: the target of a write, the
table of an index or trigger, and the named tables of {lit}`FROM` in the statement's query and in
its indexed subqueries. The syntax fixes each place as a path of {lit}`Span.select`, so the
search reads no text for a name. Each place also checks that the bytes it selects write the name
that the syntax holds, so a path that selects another node gives no place. A name that a
{lit}`WITH` definition of the statement also names is not a place, because the definition may
shadow the table. A column or an alias is no place; the editor does not describe them without
the name trace of the resolver (the editor task, part 2b). -/

open Belay.Sqlite.Model Translation

/-- A place of a statement that names a table: the table name as the syntax holds it and the
half-open byte range of its text in the SQL text. -/
structure TableSlot where
  /-- The table name as the syntax holds it. -/
  name : Identifier
  /-- The first byte of the written name, which may be quoted. -/
  start : Nat
  /-- The byte after the written name. -/
  stop : Nat
  deriving Repr, BEq

/-- The place at the path of the span when the selected bytes write the name, with ASCII case
ignored and quotes removed ({name}`leafName?`). A path that selects another node, or an empty
range, gives {lean}`(none : Option TableSlot)`. For example, the path of the table of
{lit}`INSERT INTO t VALUES (1)` selects the bytes 12 to 13. -/
def slotAt? (bytes : ByteArray) (span : Span) (path : List Nat) (name : Identifier) : Option TableSlot :=
  let (start, stop) := span.select path
  if start < stop && leafName? bytes (start, stop) == some name.folded then some { name, start, stop }
  else none

/-- The place of a named table of {lit}`FROM` at the path of its reference. A table-valued function
and a derived table name no table. The name is child 0 of the reference
({name}`Syntax.TableReference`). -/
def referenceSlot? (bytes : ByteArray) (span : Span) (path : List Nat)
    (reference : Syntax.TableReference) : Option TableSlot :=
  if reference.query.isNone && reference.arguments.isNone then slotAt? bytes span (path ++ [0]) reference.table
  else none

/-- The places of the first source and the joins of a query whose clauses start at the path
{lit}`prefix_`: the source is child 1 and the joins are child 2, and child 1 of a join is its
source ({name}`Syntax.Subquery`, {lit}`Syntax.Statement.select`). -/
def querySlots (bytes : ByteArray) (span : Span) (prefix_ : List Nat) (source : Option Syntax.TableReference)
    (joins : List Syntax.Join) : List TableSlot :=
  (source.bind (referenceSlot? bytes span (prefix_ ++ [1]))).toList ++
    (joins.zipIdx.filterMap fun (join, index) => referenceSlot? bytes span (prefix_ ++ [2, index, 1]) join.source)

/-- The places of the indexed subqueries, which the node at {lit}`path` holds as its children. The
{lit}`subqueries` field of a statement is child {lit}`field` of the statement, so its path is
{lit}`[field]`; for the query of an {lit}`INSERT ... SELECT` it is child 8 of the source, child 2 of
the statement ({name}`Syntax.SelectBody`, with the field order of {lit}`Syntax.Statement.select`). -/
def subquerySlots (bytes : ByteArray) (span : Span) (path : List Nat) (subqueries : List Syntax.Subquery) : List TableSlot :=
  subqueries.zipIdx.flatMap fun (subquery, index) => querySlots bytes span (path ++ [index]) subquery.source subquery.joins

/-- The names of the {lit}`WITH` definitions of the subqueries. -/
def definitionNames (subqueries : List Syntax.Subquery) : List (List UInt8) :=
  subqueries.filterMap fun subquery => subquery.commonTable.map (·.name.folded)

/-- The places of a statement, from its syntax and its ranges, without the places whose name a
{lit}`WITH` definition of the statement names. A statement of another form, and the body of a
trigger, have none. -/
def tableSlotsOf (bytes : ByteArray) (item : Located Syntax.Statement) : List TableSlot :=
  let span := item.span
  let target (path : List Nat) (name : Identifier) := (slotAt? bytes span path name).toList
  let (found, subqueries) : List TableSlot × List Syntax.Subquery := match item.value with
    | .select (source := source) (joins := joins) (subqueries := subqueries) .. =>
      (querySlots bytes span [] source joins ++ subquerySlots bytes span [8] subqueries, subqueries)
    | .insert (table := table) (subqueries := subqueries) .. =>
      (target [0] table ++ subquerySlots bytes span [6] subqueries, subqueries)
    | .insertSelect (table := table) (source := body) .. =>
      (target [0] table ++ querySlots bytes span [2] body.source body.joins ++
        subquerySlots bytes span [2, 8] body.subqueries, body.subqueries)
    | .update (table := table) (subqueries := subqueries) .. =>
      (target [0] table ++ subquerySlots bytes span [4] subqueries, subqueries)
    | .delete (table := table) (subqueries := subqueries) .. =>
      (target [0] table ++ subquerySlots bytes span [3] subqueries, subqueries)
    | .createIndex (table := table) .. => (target [2] table, [])
    | .addColumn table _ | .renameTable table _ | .renameColumn table .. | .dropColumn table .. => (target [0] table, [])
    | .dropTable name _ => (target [0] name, [])
    | .createTrigger (table := table) .. => (target [4] table, [])
    | .createView (query := query) (subqueries := subqueries) .. =>
      (querySlots bytes span [3] query.source query.joins ++ subquerySlots bytes span [4] subqueries, subqueries)
    | .createTable .. | .dropView .. | .dropIndex .. | .begin _ | .commit | .rollback | .pragma _
    | .dropTrigger .. => ([], [])
  found.filter fun slot => !(definitionNames subqueries).contains slot.name.folded

open Belay.Sqlite.Model

/-- Whether the text can stay without quotes: ASCII letters, digits and underscores, not starting
with a digit, and no keyword ({name}`sqliteKeywords`). -/
def writesBare (text : String) : Bool :=
  match text.toList with
  | [] => false
  | first :: _ =>
    (first.isAlpha || first == '_') && text.toList.all (fun c => c.isAlphanum || c == '_') &&
      !sqliteKeywords.contains text.toLower

/-- The text of a name in double quotes, with each quote doubled. -/
def doubleQuoted (text : String) : String := "\"" ++ text.replace "\"" "\"\"" ++ "\""

/-- The token that writes the candidate in the style of the written token. A double-quoted or
backtick token stays so; a bracketed token stays so unless the name has a closing bracket; a bare
token stays bare unless the name needs quotes. A token in single quotes, which SQLite reads as a
string, and a name with a NUL byte or invalid UTF-8 give none. For example, the candidate
{lit}`name` replaces {lit}`nmae` as {lit}`name` and replaces {lit}`"nmae"` as {lit}`"name"`. -/
def replacementToken (written : String) (candidate : Identifier) : Option String := do
  let text ← String.fromUTF8? (ByteArray.mk candidate.bytes.toArray)
  if text.contains (Char.ofNat 0) then none else
  match written.front? with
  | some '"' => some (doubleQuoted text)
  | some '`' => some ("`" ++ text.replace "`" "``" ++ "`")
  | some '[' => if text.contains ']' then none else some ("[" ++ text ++ "]")
  | some '\'' => none
  | _ => some (if writesBare text then text else doubleQuoted text)

/-! Emit SQL parameter hovers and native semantic tokens from the existing {name (full := Belay.Sqlite.ParameterPlan)}`ParameterPlan`.
Keep captured Lean expressions before coercion so users can inspect their original types. -/

open Lean Elab Term

/-- Attach the original Lean expression and a SQL description to one mapped occurrence.
Ordinary term information supplies native variable coloring. Its nested description supplies
the hover text while retaining the same expression and local context. -/
def addSqlParameterInfo (stx : Syntax) (expression : Expr) (description : String) : TermElabM Unit := do
  let term : TermInfo :=
    { stx := stx, expr := expression, lctx := ← getLCtx, elaborator := .anonymous, expectedType? := none }
  let value ← Meta.ppExpr expression
  let type ← Meta.ppExpr (← Meta.inferType expression)
  let hover := s!"```lean\n{value} : {type}\n```\n\n{description}"
  let detail : DelabTermInfo := { term with mkDocString? := some fun _ => pure hover }
  let children := ({} : PersistentArray InfoTree).push (.node (.ofDelabTermInfo detail) {})
  pushInfoTree (.node (.ofTermInfo term) children)

/-- Emit information for every parameter occurrence using its existing plan slot and SQLite
number. The supplied expressions are the actual captured Lean values before coercion or the
generated argument locals. For example, repeated {lit}`$name` occurrences retain the type
of the captured {lit}`name`; {lit}`?3` describes argument {lit}`p3` and SQLite number 3.
Missing expressions or inexact source mappings emit nothing and do not change the script. -/
def emitSqlParameterInfo (source : SqlEditorSource)
    (items : Array Translation.ParameterizedStatement) (plan : ParameterPlan)
    (expressions : List (ParameterSource × Expr)) : TermElabM Unit := do
  let file ← getFileMap
  for (item, slots) in items.toList.zip plan.slots do
    for parameter in item.parameters do
      let some (.source binding) := slots[parameter.number - 1]? | continue
      let some expression := expressions.lookup binding | continue
      let some stx := source.identifier? file parameter.start parameter.stop
        (Name.mkSimple binding.name) | continue
      let origin := match binding with
        | .variable name => s!"Captured Lean value `{name}`"
        | .argument name => s!"Generated argument `{name}`"
      addSqlParameterInfo stx expression
        s!"SQL parameter `{parameter.text}`. {origin}; SQLite parameter number {parameter.number}."

open Lean Elab Term Belay.Sqlite.Model

/-- The place of the {lit}`CREATE TABLE` of one table: the table name in folded bytes
({name}`Identifier.folded`) and the source range of the written name. -/
structure TableOrigin where
  /-- The table name in folded bytes. -/
  table : List UInt8
  /-- The module and the range of the table name in the {lit}`CREATE TABLE`. -/
  location : DeclarationLocation

/-- The origins of the tables of one {lit}`db!` term: the declaration that holds the term, the
hash of the database literal in the term and one origin for each table of the final catalog with a
known place. -/
structure DatabaseOrigins where
  /-- The declaration whose value is the {lit}`db!` term. -/
  declaration : Name
  /-- The hash ({name}`Lean.Expr.hash`) of the database literal in the term that {lit}`db!` built. -/
  literalHash : UInt64
  /-- The tables with a known origin. -/
  origins : Array TableOrigin

/-- The environment extension of the origins, one entry for each declaration with a {lit}`db!`
term. Entries of imported modules are available after the import. -/
initialize tableOriginsExtension : SimplePersistentEnvExtension DatabaseOrigins (NameMap DatabaseOrigins) ←
  registerSimplePersistentEnvExtension {
    name := `Belay.Sqlite.tableOrigins
    addEntryFn := fun origins entry => origins.insert entry.declaration entry
    addImportedFn := fun imported =>
      imported.foldl (init := {}) fun origins entries =>
        entries.foldl (fun origins entry => origins.insert entry.declaration entry) origins
    asyncMode := .sync }

/-- The longest chain of constants that stand for each other ({lit}`def c := b`, {lit}`def b := a`)
that {lit}`originsOf` follows from the database term to a {lit}`db!` declaration. A chain that is
longer gives no origin, so the table names of that database get no jump. -/
def aliasChainLimit : Nat := 64

open Lean Elab Term Meta Belay.Sqlite.Model

/-- Attach a hover to the mapped range of a column. The term information is a local variable of the
type {name}`Belay.Sqlite.Model.Value`, so the server colors the token as a variable; the nested
information supplies the hover text. -/
def addSqlColumnInfo (identifier : Syntax) (description : String) : TermElabM Unit :=
  withLocalDeclD identifier.getId (Lean.mkConst ``Belay.Sqlite.Model.Value) fun row => do
    let term : TermInfo :=
      { stx := identifier, expr := row, lctx := ← getLCtx, elaborator := .anonymous, expectedType? := none }
    let detail : DelabTermInfo := { term with mkDocString? := some fun _ => pure description, explicit := false }
    pushInfoTree (.node (.ofTermInfo term) (({} : PersistentArray InfoTree).push (.node (.ofDelabTermInfo detail) {})))

/-- Attach a hover with no semantic token to the mapped range of an expression. -/
def addSqlHoverInfo (identifier : Syntax) (description : String) : TermElabM Unit := do
  let term : TermInfo :=
    { stx := identifier, expr := mkStrLit "", lctx := ← getLCtx, elaborator := .anonymous, expectedType? := none }
  let detail : DelabTermInfo := { term with mkDocString? := some fun _ => pure description, explicit := false }
  pushInfoTree (.node (.ofTermInfo term) (({} : PersistentArray InfoTree).push (.node (.ofDelabTermInfo detail) {})))

/-- Offer the replacement tokens at the identifier as code actions: one suggestion for the unique
nearest name, a list for a tie. Nothing is offered for the empty list. -/
def suggestCorrections (identifier : Syntax) (written : String) (tokens : List String) : TermElabM Unit := do
  let suggestion (token : String) : Lean.Meta.Tactic.TryThis.Suggestion :=
    { suggestion := .string token, toCodeActionTitle? := some fun text => s!"Replace {written} with {text}" }
  match tokens with
  | [] => pure ()
  | [only] => Lean.Meta.Tactic.TryThis.addSuggestion identifier (suggestion only) (header := "Nearest name in scope:")
  | several =>
    Lean.Meta.Tactic.TryThis.addSuggestions identifier (several.map suggestion).toArray
      (header := "Names in scope at the same distance:")

/-! Native editor information for a table name in SQL text: a hover with the catalog facts, a
go-to-definition target when the table has a known origin, and a semantic token. Lean offers
semantic coloring from term information only for local variables and for the field of a
projection, so a table name takes the field coloring ({lit}`property`) through the same syntax
node that Lean uses for a projection ({name}`Lean.Parser.Term.identProjKind`). -/

/-- Attach a hover and an optional definition target to the identifier of a mapped table name.
The term information has the name as a string literal, so the server finds no Lean declaration to
jump to; only the origin {lit}`location?` is a target. The nested information supplies the hover
text, as for a parameter ({name}`addSqlParameterInfo`). -/
def addSqlTableInfo (identifier : Syntax) (name : String) (description : String)
    (location? : Option DeclarationLocation) : TermElabM Unit := do
  let stx := Syntax.node .none Parser.Term.identProjKind #[identifier]
  let term : TermInfo :=
    { stx, expr := mkStrLit name, lctx := ← getLCtx, elaborator := .anonymous, expectedType? := none }
  let detail : DelabTermInfo :=
    { term with mkDocString? := some fun _ => pure description, location?, explicit := false }
  let children := ({} : PersistentArray InfoTree).push (.node (.ofDelabTermInfo detail) {})
  pushInfoTree (.node (.ofTermInfo term) children)

end Belay.Sqlite
