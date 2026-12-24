import Belay.Sqlite.Program.StatementDiagnostics
import Belay.Sqlite.Program.EditorMetadata

set_option doc.verso true

/-! The places in the SQL text where the name trace of a statement gives the editor a decision
(the editor task, part 2b). The trace comes from the resolver run that decides the statement
({lit}`Belay.Sqlite.Model.SchemaConnection.prepareTraced`), so the editor never rebuilds a scope and never
searches for the text of a name. This module only turns the occurrences of a trace into byte ranges
of the SQL text:

- an occurrence in the body of a stored view is not at a path of the text, so it gives no place;
- two records that describe one decision (a {lit}`WITH` definition that the resolver copies for each
  use) give one place, and records that disagree about one decision give none, because the editor
  never guesses between them;
- the bytes at the path of a named occurrence must write that name, so a path that selects another
  node gives no place. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model Translation

/-- A place of the SQL text and the decisions of the resolver about it. A place of a name has one
decision. The place of a comparison has one decision for each operand pair that the expression
compares, for example two for {lit}`x BETWEEN low AND high`. -/
structure NameSite where
  /-- The first byte of the range in the SQL text. -/
  start : Nat
  /-- The byte after the range. -/
  stop : Nat
  /-- The decisions at the path, in the order of the trace. -/
  occurrences : List NameOccurrence

/-- What identifies one decision of the resolver: where it was made, what the occurrence is, and for
a comparison which operand pair. Two records with one key describe the same decision. -/
def decisionOf (occurrence : NameOccurrence) : List Nat × NameRole × Option ComparisonForm :=
  (occurrence.path, occurrence.role, match occurrence.result with
    | .compared form _ _ => some form
    | .found _ | .ambiguous _ | .missing .. | .source _ | .schema _ | .resultColumn _ | .declares
    | .unreached _ => none)

/-- The records of exact paths that agree about their decision: a record that appears more than once
counts once, and the records of a decision that has two different results are left out. -/
def agreedOccurrences (trace : NameTrace) : List NameOccurrence :=
  let distinct := (trace.filter (·.exact)).eraseDups
  distinct.filter fun occurrence => (distinct.filter (decisionOf · == decisionOf occurrence)).length == 1

/-- Whether the bytes of the range write the name of the occurrence. An occurrence without a name,
such as a comparison, accepts any range. -/
def writesName (bytes : ByteArray) (range : Nat × Nat) (occurrence : NameOccurrence) : Bool :=
  match occurrence.name with
  | some name => leafName? bytes range == some name.folded
  | none => true

/-- The places of a statement from the trace of its resolution ({name}`agreedOccurrences`). The path
of each place selects its range in the statement's span ({name}`Span.select`). A range that is empty,
that ends after the text, or that does not write the name of a decision gives no place. For example,
the trace of {lit}`SELECT nmae FROM t` against {lit}`t(name)` has the place of bytes 7 to 11, with
one decision, a missing column. -/
def nameSites (bytes : ByteArray) (item : Located Syntax.Statement) (trace : NameTrace) : List NameSite :=
  let agreed := agreedOccurrences trace
  (agreed.map (·.path)).eraseDups.filterMap fun path =>
    let here := agreed.filter (·.path == path)
    let (start, stop) := item.span.select path
    if start < stop && stop ≤ bytes.size && here.all (writesName bytes (start, stop)) then
      some { start, stop, occurrences := here }
    else none

/-! The hover text of a table: the catalog facts of {name}`Belay.Sqlite.Model.CatalogTable` in plain words, and the
row count when the editor knows the rows. -/

open Belay.Sqlite.Model

/-- The SQL name of a collation, for example {assert}`collationName .nocase = "NOCASE"`. -/
def collationName : Collation → String
  | .binary => "BINARY"
  | .nocase => "NOCASE"
  | .rtrim => "RTRIM"

/-- The words after a column name in the hover: the declared type, or {lit}`no declared type`, then
{lit}`PRIMARY KEY` when the column is in the primary key, {lit}`NOT NULL`, {lit}`UNIQUE` when a
single-column unique constraint holds it, and {lit}`COLLATE` with a collation other than
{lit}`BINARY`. -/
def columnFacts (table : CatalogTable) (position : Nat) (column : CatalogColumn) : String :=
  let unique := table.uniqueKeys.any (· == [position])
  let facts : List String :=
    [column.declaredType.getD "no declared type"] ++
    (if table.primaryKey.contains position then ["PRIMARY KEY"] else []) ++
    (if column.notNull then ["NOT NULL"] else []) ++
    (if unique then ["UNIQUE"] else []) ++
    (if column.collation == .binary then [] else [s!"COLLATE {collationName column.collation}"])
  ", ".intercalate facts

/-- The line about the rows: the count, or nothing when the editor does not know the rows. -/
def rowsLine : Option Nat → List String
  | some 1 => ["1 row at this point of the script."]
  | some count => [s!"{count} rows at this point of the script."]
  | none => []

/-- The Markdown hover of the table {lit}`name` in the database called {lit}`owner` (a Lean
declaration, when the database term is one): the columns with their declared types and
constraints, the table options, and the row count when {lit}`rows` holds it. For example, the table
{lit}`t(a INTEGER PRIMARY KEY)` of {lit}`shop` with two rows reads
{lit}`Table t of shop. 1 column. ... 2 rows at this point of the script.` -/
def tableDescription (owner : Option Lean.Name) (name : Identifier) (table : CatalogTable)
    (rows : Option Nat) : String :=
  let where_ := owner.elim "" fun database => s!" of `{database}`"
  let columns := table.columns.zipIdx.map fun (column, position) =>
    s!"- `{column.name}`: {columnFacts table position column}"
  let options := (if table.withoutRowid then ["WITHOUT ROWID"] else []) ++ (if table.strict then ["STRICT"] else [])
  "\n".intercalate ([s!"Table `{name}`{where_}."] ++ columns ++
    (if options.isEmpty then [] else [", ".intercalate options ++ "."]) ++ rowsLine rows)

/-! Safe corrections of an unknown name (the editor task, part 2b). The name trace gives, for a
name that no scope has, the names that are legal at that place with their scope sources. This
module ranks them and writes the replacement token. It looks at no scope itself. A correction
changes only the one token of the name. It keeps the quote style that the written token has, and it
gives up when it cannot write the candidate safely in that style. -/

/-- The largest case-folded edit distance between a misspelled name and a name that the editor
offers in its place. A name further away is more likely another name than a typo. -/
def correctionDistanceLimit : Nat := 2

/-- The name that a candidate stands for. -/
def candidateName : Candidate → Identifier
  | .column binding => binding.column.name
  | .resultAlias name _ => name
  | .source source => source.name
  | .catalogObject _ name _ => name

/-- The ASCII-folded name as text, or none for bytes that are not UTF-8. -/
def foldedText (name : Identifier) : Option String := String.fromUTF8? (ByteArray.mk name.folded.toArray)

/-- The edit distance of the folded names when it is at least 1 and at most
{name}`correctionDistanceLimit`. A name at distance 0 is the same name for SQLite, so it is no
correction. For example, {lit}`nmae` and {lit}`name` are at distance 2. -/
def nearDistance? (written candidate : Identifier) : Option Nat := do
  let distance ← Lean.EditDistance.levenshtein (← foldedText written) (← foldedText candidate) correctionDistanceLimit
  if 0 < distance && distance ≤ correctionDistanceLimit then some distance else none

/-- The candidates at the smallest edit distance, one name for each folded spelling, in the order
of their folded spelling, so that the order does not depend on the scope. One name is the unique
nearest name; several are a tie, and the editor lists them without choosing. No near name gives the
empty list. -/
def nearestNames (written : Identifier) (candidates : List Candidate) : List Identifier :=
  let distinct := candidates.foldl (fun names candidate =>
    if names.any (·.sameName (candidateName candidate)) then names else names ++ [candidateName candidate]) []
  let scored := distinct.filterMap fun name => (nearDistance? written name).map (name, ·)
  match scored.map (·.2) |>.min? with
  | none => []
  | some best =>
    let nearest := (scored.filter (·.2 == best)).map (·.1)
    nearest.mergeSort fun left right => (foldedText left).getD "" ≤ (foldedText right).getD ""

/-- Whether the editor may correct a name in this role. An alias that the statement declares, and
a comparison, name nothing that a scope could supply. -/
def roleCorrectable : NameRole → Bool
  | .tableReference | .columnReference | .columnTarget | .qualifier => true
  | .aliasDeclaration | .resultAlias | .comparisonSite => false

/-- Whether the editor may correct a name that was missing in this use: an error, or the text
literal of the double-quote fallback. The keywords {lit}`TRUE` and {lit}`FALSE` and the rowid names
are not typos. -/
def useCorrectable : MissingUse → Bool
  | .error | .textLiteral => true
  | .booleanKeyword | .rowidName => false

/-- The unknown name of a place that offers a correction: the occurrence that no scope has, as an
error or as the text literal of the double-quote fallback, with the candidates of its place. -/
def unknownName? (site : NameSite) : Option (Identifier × MissingUse × List Candidate) :=
  site.occurrences.findSome? fun occurrence => match occurrence.result, occurrence.name with
    | .missing use candidates, some name =>
      if roleCorrectable occurrence.role && useCorrectable use then some (name, use, candidates) else none
    | .missing .., none | .found _, _ | .ambiguous _, _ | .source _, _ | .schema _, _
    | .resultColumn _, _ | .declares, _ | .compared .., _ | .unreached _, _ => none

/-- The replacement tokens for the unknown name of a place: one for the unique nearest name, all of
a tie in the order of {name}`nearestNames`. The list is empty when no name is near, and also when
one of the nearest names cannot be written safely ({name}`replacementToken`), because a partial list
would hide an option of the tie. -/
def correctionTokens (written : String) (name : Identifier) (candidates : List Candidate) : List String :=
  (nearestNames name candidates).mapM (replacementToken written) |>.getD []

open Belay.Sqlite.Model

/-- What a source of a scope is, in a few words. -/
def sourceKindWords : SourceKind → String
  | .baseTable => "table"
  | .initialTable => "table of the initial database"
  | .storedView => "view"
  | .commonTable => "WITH definition"
  | .derivedTable => "subquery"
  | .tableFunction => "table-valued function"
  | .proposedRow => "proposed row of the upsert"
  | .triggerRow => "trigger row"

/-- Use the source's own catalog to show the table or view behind an alias.
A TEMP source identifies its owner even if the same name exists in MAIN. -/
def sourceWords (catalogs : Schemas Catalog) (source : SourceRef) : String := Id.run do
  let kind := sourceKindWords source.kind
  let fallback := s!"{kind} `{source.name}`"
  let .current owner := source.origin | return fallback
  let some catalog := catalogs.get owner | return fallback
  let some object := source.position.bind (catalog[·]?) | return fallback
  let schema := if owner == .main then "" else
    (catalogs.slotName owner).elim "" fun name => s!" in `{name}`"
  let alias := if object.name.sameName source.name then "" else s!" (alias `{source.name}`)"
  return s!"{kind} `{object.name}`{schema}{alias}"

open Lean Elab Term Meta Belay.Sqlite.Model

/-- The warning for a double-quoted name that the resolver reads as a text literal. It states that
interpretation and does not claim anything about the statement that uses the literal. -/
def doubleQuoteWarning (written : String) (name : Identifier) : String :=
  s!"No column in scope has the name {written}, so SQLite reads it as the text literal '{name}'. " ++
    "Write the text in single quotes, or write the name of a column in scope"

/-- The written text of a range of the SQL bytes. -/
def writtenText (bytes : ByteArray) (site : NameSite) : String :=
  (String.fromUTF8? (bytes.extract site.start site.stop)).getD ""

/-- Emit the information of an unknown name of a place: the warning of the double-quote fallback at
the occurrence, and the corrections at the exactly mapped identifier. A correction that the literal
cannot take ({name}`SqlEditorSource.accepts`), such as a quoted name in a raw literal without
{lit}`#`, is not offered; the list is all or nothing, so a tie never hides an option. -/
def emitUnknownName (source : SqlEditorSource) (file : FileMap) (bytes : ByteArray) (site : NameSite)
    (name : Identifier) (use : MissingUse) (candidates : List Candidate) : TermElabM Unit := do
  let written := writtenText bytes site
  if use matches .textLiteral then
    if let some ref := source.warningRef? file site.start site.stop then
      logWarningAt ref (doubleQuoteWarning written name)
  let tokens := correctionTokens written name candidates
  if tokens.all (source.accepts site.start site.stop) then
    if let some identifier := source.identifier? file site.start site.stop Name.anonymous then
      suggestCorrections identifier written tokens

/-- The columns that the resolver found for a column name, or none for any other occurrence. A name
that is ambiguous has no found column, so the editor describes none. -/
def foundColumns? (occurrence : NameOccurrence) : Option (List Binding) :=
  match occurrence.result with
  | .found bindings =>
    match occurrence.role with
    | .columnReference | .columnTarget => if bindings.isEmpty then none else some bindings
    | .tableReference | .qualifier | .aliasDeclaration | .resultAlias | .comparisonSite => none
  | .ambiguous _ | .missing .. | .source _ | .schema _ | .resultColumn _ | .declares | .compared ..
  | .unreached _ => none

/-! The hover text of a name and of a comparison, in plain words (the editor task, part 2b). The
text states what the resolver decided, as the name trace holds it ({name}`Belay.Sqlite.Model.NameOccurrence`).
A column that a catalog table declares shows its declared type and its constraints. A column of a
derived table, a view or a {lit}`WITH` definition shows that its properties are inferred, and which
declared type its base column has, so a reader does not take an inferred property for a declared one. -/

/-- The SQL name of an affinity, for example {assert}`affinityName .integer = "INTEGER"`. -/
def affinityName : Affinity → String
  | .integer => "INTEGER"
  | .real => "REAL"
  | .text => "TEXT"
  | .blob => "BLOB"
  | .numeric => "NUMERIC"

/-- The affinity in words, or {lit}`none` for an expression that has no affinity. -/
def affinityWords (affinity : Option Affinity) : String := (affinity.map affinityName).getD "none"

/-- The constraints that hold a column, in the order of the declaration. -/
def constraintWords (constraints : ColumnConstraints) : List String :=
  [("PRIMARY KEY", constraints.primaryKey), ("UNIQUE", constraints.unique),
    ("FOREIGN KEY", constraints.foreignKey), ("NOT NULL", constraints.notNull)].filterMap
    fun (words, holds) => if holds then some words else none

/-- The lines about the column itself: for a declared column its type and constraints, for a derived
column what the resolver infers, then the affinity and the collation that a comparison uses. -/
def columnPropertyLines (column : BoundColumn) : List String :=
  let comparison := [s!"Affinity in comparisons: {affinityWords column.affinity}.",
    s!"Collation: {collationName column.collation}."]
  match column.origin with
  | .declared constraints =>
    [s!"Declared type: {column.declaredType.getD "none"}.",
      match constraintWords constraints with
      | [] => "Constraints: none."
      | held => s!"Constraints: {", ".intercalate held}."] ++ comparison
  | .inferred originType =>
    ["Derived column: the resolver infers its properties, and no declaration holds them.",
      match originType with
      | some declared => s!"The declared type of its base column is {declared}."
      | none => "No base column with a declared type gives it a type."] ++ comparison

/-- The hover text of a column that the resolver found: one paragraph for the column, or one for
each column that a join merged ({lit}`USING` or {lit}`NATURAL`), which all hold the name. -/
def columnDescription (catalogs : Schemas Catalog) (bindings : List Binding) : String :=
  let paragraph (binding : Binding) : String :=
    "\n".intercalate (s!"Column `{binding.column.name}` of {sourceWords catalogs binding.source}." ::
      columnPropertyLines binding.column)
  match bindings with
  | [only] => paragraph only
  | _ => "\n\n".intercalate (["The join merged these columns under one name."] ++ bindings.map paragraph)

/-- The kind of comparison in words. -/
def comparisonWords : ComparisonForm → String
  | .operator _ => "This comparison"
  | .inList => "This IN list"
  | .inQuery => "This IN subquery"
  | .betweenLow => "The lower bound of BETWEEN"
  | .betweenHigh => "The upper bound of BETWEEN"
  | .caseWhen => "This WHEN value of CASE"

/-- The hover text of one comparison: the affinity that SQLite applies to the operands, or that it
applies none, and the collation. -/
def comparisonLine (form : ComparisonForm) (affinity : Option Affinity) (collation : Collation) : String :=
  let applied := match affinity with
    | some chosen => s!"applies {affinityName chosen} affinity to the operands"
    | none => "applies no affinity, so it compares the values as they are"
  s!"{comparisonWords form} {applied}. Collation: {collationName collation}."

/-- The hover text of the comparisons at a place, one line for each: two for
{lit}`x BETWEEN low AND high`. A decision that is no comparison adds nothing. -/
def comparisonDescription (occurrences : List NameOccurrence) : String :=
  "\n".intercalate (occurrences.filterMap fun occurrence => match occurrence.result with
    | .compared form affinity collation => some (comparisonLine form affinity collation)
    | .found _ | .ambiguous _ | .missing .. | .source _ | .schema _ | .resultColumn _ | .declares
    | .unreached _ => none)

/-! The native editor information of the names that the name trace decided (the editor task,
part 2b): a hover and a semantic token for a column, a hover for a comparison, and, for a name that
no scope has, a warning for the double-quote fallback and the code actions that correct the name.
Lean derives semantic tokens from term information only for a local variable, so a column is
the local {lit}`variable` of the row, with the hover text of the resolver. The correction uses the
native "try this" mechanism, whose code action replaces exactly the range of the identifier. -/

/-- Emit the editor information of one place: the hover of a found column, the hover of the
comparisons, and the warning and corrections of an unknown name. A name that is ambiguous gets no
hover, because no column is the one that the resolver chose. -/
def emitNameSite (source : SqlEditorSource) (file : FileMap) (bytes : ByteArray) (catalogs : Schemas Catalog)
    (site : NameSite) : TermElabM Unit := do
  let comparison := comparisonDescription site.occurrences
  if !comparison.isEmpty then
    if let some identifier := source.identifier? file site.start site.stop Name.anonymous then
      addSqlHoverInfo identifier comparison
  for occurrence in site.occurrences do
    if let some bindings := foundColumns? occurrence then
      let name := (occurrence.name.map (Name.mkSimple ∘ toString)).getD Name.anonymous
      if let some identifier := source.identifier? file site.start site.stop name then
        addSqlColumnInfo identifier (columnDescription catalogs bindings)
  if let some (name, use, candidates) := unknownName? site then
    emitUnknownName source file bytes site name use candidates

end Belay.Sqlite
