import Belay.Sqlite.Check.DocInputs
import Belay.Sqlite.Program.Monad
import Belay.Sqlite.Check.DocObservation

set_option doc.verso true

/-! The expected-text comments of a checked SQL documentation block. The text of a block ends
with a group of standalone {lit}`--` lines when the example states its expected text. Whether a
{lit}`--` starts a comment depends on the SQL lexical state, so this module reads the text one
character at a time and does not search for substrings. -/

namespace Belay.Sqlite.SqlDoc

/-- Where the reader is in the SQL text. Quote modes end at their closing character; a doubled
quote leaves and re-enters the mode, which keeps the escaped quote inside the literal. -/
inductive LexicalState where
  /-- Outside every string, quoted name and comment. -/
  | code
  /-- Inside {lit}`'...'`. -/
  | singleQuoted
  /-- Inside {lit}`"..."`. -/
  | doubleQuoted
  /-- Inside a backtick name. -/
  | backtickQuoted
  /-- Inside {lit}`[...]`. -/
  | bracketQuoted
  /-- Inside {lit}`/* ... */`, which SQLite ends at the end of the text when unclosed. -/
  | blockComment
  /-- Inside a {lit}`--` comment, which ends at the next newline. -/
  | lineComment
  deriving BEq

/-- One line of the text: its characters, and whether the reader was outside strings, quoted
names and comments where the line starts. -/
structure SourceLine where
  /-- The characters of the line, without the newline. -/
  text : String
  /-- Whether the line starts in {name}`LexicalState.code`. -/
  startsInCode : Bool

/-- The state after one character; the second character decides the two-character tokens
{lit}`--`, {lit}`/*` and {lit}`*/`. The result also tells whether the second character is part
of the token and must be skipped. -/
def advance (state : LexicalState) (current : Char) (following : Option Char) : LexicalState × Bool :=
  match state with
  | .code =>
    if current == '\'' then (.singleQuoted, false)
    else if current == '"' then (.doubleQuoted, false)
    else if current == '`' then (.backtickQuoted, false)
    else if current == '[' then (.bracketQuoted, false)
    else if current == '-' && following == some '-' then (.lineComment, true)
    else if current == '/' && following == some '*' then (.blockComment, true)
    else (.code, false)
  | .singleQuoted => (if current == '\'' then .code else state, false)
  | .doubleQuoted => (if current == '"' then .code else state, false)
  | .backtickQuoted => (if current == '`' then .code else state, false)
  | .bracketQuoted => (if current == ']' then .code else state, false)
  | .blockComment =>
    if current == '*' && following == some '/' then (.code, true) else (state, false)
  | .lineComment => (state, false)

/-- The reader while it scans the text: the lexical state, whether the next character is the
second character of a two-character token, and the line so far. -/
structure Reader where
  /-- The lexical state after the characters read. -/
  state : LexicalState := .code
  /-- Whether the next character completes a two-character token. -/
  completesToken : Bool := false
  /-- Whether the line in progress started in {name}`LexicalState.code`. -/
  lineStartsInCode : Bool := true
  /-- The characters of the line in progress, last first. -/
  current : List Char := []
  /-- The lines that a newline has ended, in order. -/
  finished : List SourceLine := []

/-- Read one character with the character after it. A newline ends the line and a {lit}`--`
comment; every other state continues on the next line. -/
def Reader.read (reader : Reader) (character : Char) (following : Option Char) : Reader :=
  if character == '\n' then
    let next := if reader.state == .lineComment then LexicalState.code else reader.state
    { state := next, lineStartsInCode := next == .code,
      finished := reader.finished ++ [{ text := String.ofList reader.current.reverse,
                                        startsInCode := reader.lineStartsInCode }] }
  else if reader.completesToken then
    { reader with completesToken := false, current := character :: reader.current }
  else
    let (state, completesToken) := advance reader.state character following
    { reader with state, completesToken, current := character :: reader.current }

/-- The lines of the text, each with the lexical state where it starts. A string or block
comment can span lines. The text always gives at least one line; text that ends with a newline
gives a last, empty line. -/
def sourceLines (body : String) : List SourceLine :=
  let characters := body.toList
  let reader := (characters.zip ((characters.drop 1).map some ++ [none])).foldl
    (fun reader (character, following) => reader.read character following) ({} : Reader)
  reader.finished ++ [{ text := String.ofList reader.current.reverse, startsInCode := reader.lineStartsInCode }]

/-- Whether the character is SQL white space, which SQLite skips between tokens. -/
def isSqlSpace (character : Char) : Bool :=
  character == ' ' || character == '\t' || character == '\n' || character == '\r' || character == '\u000C'

/-- Whether the line has no character except white space. -/
def SourceLine.isBlank (line : SourceLine) : Bool := line.text.toList.all isSqlSpace

/-- Whether the line is a comment of its own: it starts outside strings and comments, and its
first character after white space starts {lit}`--`. -/
def SourceLine.isStandaloneComment (line : SourceLine) : Bool :=
  line.startsInCode && (line.text.toList.dropWhile isSqlSpace).take 2 == ['-', '-']

/-- The text of an expected line: the white space before the marker and the marker are removed,
then at most one following space. The rest is kept, including trailing spaces. A final carriage
return belongs to the line ending and is not part of the text. -/
def SourceLine.expectedText (line : SourceLine) : String :=
  let withoutReturn := if line.text.toList.getLast? == some '\r' then line.text.dropEnd 1 |>.copy else line.text
  match (withoutReturn.toList.dropWhile isSqlSpace).drop 2 with
  | ' ' :: rest => String.ofList rest
  | rest => String.ofList rest

/-- The expected text of a block: the final contiguous group of standalone {lit}`--` lines,
after the white space lines at the end are ignored. The lines of the group are joined by
newlines, with no newline at the end. Earlier comments, comments that follow SQL on their line,
and any {lit}`--` inside a string, quoted name or block comment are not part of it. A text with
no such group expects the empty text. For example,
the text {lit}`SELECT 1;`, a newline, {lit}`-- 1`, a newline, {lit}`-- 2` gives the text {lit}`1`, a
newline, {lit}`2`. -/
def expectedComments (body : String) : String :=
  let reversed := (sourceLines body).reverse.dropWhile SourceLine.isBlank
  let group := reversed.takeWhile SourceLine.isStandaloneComment
  "\n".intercalate (group.reverse.map SourceLine.expectedText)

open Belay.Sqlite.Model

/-- Why a block stops at a statement. -/
inductive Stop where
  /-- The statement fails in SQLite. The diagnostic holds SQLite's message at its range of the
  SQL text, and the text is what the user can do next. -/
  | sqlFailure (diagnostic : Diagnostic) (action : String)
  /-- The model does not describe the statement, so the run ends. The diagnostic holds the
  reason at its range. -/
  | outsideModel (diagnostic : Diagnostic)

/-- The reason a block can give for a clock that the environment does not have. -/
def clockHint (reason : String) : String :=
  if reason == clockUnmodeled then
    s!"{reason}, or give the block a clock with (env := name) for a closed definition of the environment"
  else reason

open Lean Elab Term Belay.Sqlite

/-- The syntax where a problem is shown. -/
def problemReference (header : Header) : Place → Option Syntax
  | .sql _ _ => none
  | .header "values" => header.explicitValues.map (·.reference)
  | .header name => (header.bindings.find? (·.name == name)).map (·.reference)

/-- Log each problem at its SQL token or its header argument. -/
def reportProblems (source : BlockSource) (header : Header) (problems : List Problem) : TermElabM Unit :=
  for problem in problems do
    match problem.place with
    | .sql start stop => source.reportSql start stop problem.message
    | place => logErrorAt ((problemReference header place).getD source.block) problem.message

/-- The message when an expected failure compares to a different one. -/
def errorMismatch (expected actual : String) : String :=
  s!"SQL error mismatch\nexpected message: {repr expected}\nactual message: {repr actual}\n\
    Correct the SQL, or write the actual message in the comment lines at the end of the block"

/-! The first statement of a checked SQL documentation block that does not return a result:
an SQL failure, or a statement outside the model. The message uses the actual values bound to
the statement and the actual clock, and the connection as the earlier statements left it. The
model's run supplies all behavior; this module only finds the statement and asks for its
message. -/

open Belay.Sqlite.Model Translation

/-- The position of the first output that is an error or outside the model, if there is one. -/
def firstStop? (outputs : List Output) : Option Nat :=
  outputs.findIdx? fun
    | .error _ | .unmodeled _ => true
    | .rows _ | .done _ | .oneOf _ | .permitted _ => false

/-- Explain the output at the position of the script: the message of the failed statement for the
connection that the earlier statements leave, with the values of the statement and the clock of the
environment, or the reason that the model gives for the statement. The statements are those
that translation gave, and the script holds their values. -/
def explainStop (bytes : ByteArray) (database : Database) (environment : Env)
    (items : Array ParameterizedStatement) (script : Script) (outputs : List Output) (index : Nat) :
    Option Stop := do
  let item := (items[index]?.map (·.statement))
  let item ← item
  let (_, values) ← script.statements[index]?
  let connection := (runScriptFrom runContext environment.clock 0 (database.raw.connection environment.counters)
    (script.statements.take index)).connection
  match outputs[index]? with
  | some (.error code) =>
    let (diagnostic, action) := failureParts environment.clock bytes index connection item values code
    some (.sqlFailure diagnostic action)
  | some (.unmodeled reason) =>
    let diagnostic := endedDiagnostic connection item (clockHint reason)
    some (.outsideModel diagnostic)
  | some (.rows _) | some (.done _) | some (.oneOf _) | some (.permitted _) | none => none

end Belay.Sqlite.SqlDoc
