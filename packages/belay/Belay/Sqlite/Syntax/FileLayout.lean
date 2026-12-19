import Belay.Sqlite.Syntax.Literals

set_option doc.verso true

/-! The comments of an SQL file, found the way SQLite's tokenizer finds them (ADR 0017, S7).
The file markers of {lit}`sql_file` and {lit}`sql_module` are comments, so a marker-like text in
a string, a quoted name or a block comment must not count. The scan is on UTF-8 bytes, like
the parser's ranges, and needs no parse tree. -/

namespace Belay.Sqlite

/-- A comment of the SQL text, as the half-open UTF-8 byte range of its characters. A line
comment ends before its newline. -/
structure SqlComment where
  /-- The byte of the first {lit}`-` or {lit}`/`. -/
  start : Nat
  /-- The byte after the comment. -/
  stop : Nat
  /-- Whether the comment is a {lit}`--` line comment, not a block comment. -/
  isLine : Bool
  deriving Repr, BEq, Inhabited

/-- The byte after the quoted text that starts at {lit}`start` with the quote byte; a doubled
quote stays inside. An unterminated quote ends at the end of the text. -/
private def quotedStop (bytes : ByteArray) (start : Nat) (quote : UInt8) : Nat := Id.run do
  let mut index := start + 1
  while index < bytes.size do
    if bytes[index]! == quote then
      if bytes[index + 1]? == some quote then index := index + 2 else return index + 1
    else index := index + 1
  return bytes.size

/-- The first byte at or after {lit}`from` that is {lit}`target`, or the end of the text. -/
private def findByte (bytes : ByteArray) (target : UInt8) (start : Nat) : Nat := Id.run do
  let mut index := start
  while index < bytes.size && bytes[index]! != target do index := index + 1
  return index

/-- The byte after the block comment that starts at {lit}`start`, or the end of the text when it
is not closed. -/
private def blockStop (bytes : ByteArray) (start : Nat) : Nat := Id.run do
  let mut index := start + 2
  while index < bytes.size do
    if bytes[index]! == 42 && bytes[index + 1]? == some 47 then return index + 2
    index := index + 1
  return bytes.size

/-- Every comment of the text outside single-quoted strings, double-quoted and backtick names,
and bracketed names, in text order. For example, in {lit}`SELECT '--x' -- y` the one comment
is {lit}`-- y`. -/
def sqlComments (bytes : ByteArray) : Array SqlComment := Id.run do
  let mut comments := #[]
  let mut index := 0
  while index < bytes.size do
    let byte := bytes[index]!
    if byte == 39 || byte == 34 || byte == 96 then
      index := quotedStop bytes index byte
    else if byte == 91 then
      index := min bytes.size (findByte bytes 93 (index + 1) + 1)
    else if byte == 45 && bytes[index + 1]? == some 45 then
      let stop := findByte bytes 10 index
      comments := comments.push { start := index, stop, isLine := true }
      index := stop
    else if byte == 47 && bytes[index + 1]? == some 42 then
      let stop := blockStop bytes index
      comments := comments.push { start := index, stop, isLine := false }
      index := stop
    else index := index + 1
  return comments

/-- Whether the byte is a space, tab, carriage return or newline. -/
def isSqlSpace (byte : UInt8) : Bool := byte == 32 || byte == 9 || byte == 13 || byte == 10

/-- The end of a statement's range without the comments and spaces that the parser leaves in it
after its last token. A statement without a final semicolon can carry a trailing comment, which
is not part of the statement and can hold a marker. -/
def statementContentStop (bytes : ByteArray) (comments : Array SqlComment) (start stop : Nat) : Nat := Id.run do
  let mut end_ := stop
  let mut changed := true
  while changed do
    changed := false
    while end_ > start && isSqlSpace bytes[end_ - 1]! do
      end_ := end_ - 1
      changed := true
    if let some comment := comments.find? (fun comment => comment.stop == end_ && start ≤ comment.start) then
      end_ := comment.start
      changed := true
  return end_

/-! The markers of an SQL file (ADR 0017, S7): sqlc-style {lit}`-- name: id :one` entries and
goose or dbmate migration directions. A marker is a line comment alone on its line, outside every
statement, so text that only looks like one in a string, a block comment or a trigger body is
not a marker. Positions are UTF-8 byte offsets of the whole file. -/

/-- The migration direction a marker begins. -/
inductive MigrationDirection where
  /-- The forward migration. -/
  | up
  /-- The reverse migration. -/
  | down
  deriving BEq, Repr, Inhabited

/-- The tool whose marker spelling a direction marker uses. -/
inductive MigrationConvention where
  /-- {lit}`-- +goose Up` and {lit}`-- +goose Down`. -/
  | goose
  /-- {lit}`-- migrate:up` and {lit}`-- migrate:down`. -/
  | dbmate
  deriving BEq, Repr, Inhabited

/-- What a marker comment says. -/
inductive MarkerKind where
  /-- {lit}`-- name: id` with an optional ignored sqlc suffix such as {lit}`:one`. -/
  | named (name : String) (suffix : Option String)
  /-- A comment that starts {lit}`name:` but is not one identifier and an optional suffix. -/
  | malformedName (text : String)
  /-- A standalone migration direction. -/
  | direction (convention : MigrationConvention) (direction : MigrationDirection)
  deriving BEq, Repr, Inhabited

/-- One marker with the documentation lines that follow it. -/
structure SqlMarker where
  /-- The first byte of the marker comment. -/
  start : Nat
  /-- The byte after the marker comment. -/
  stop : Nat
  /-- The meaning of the marker. -/
  kind : MarkerKind
  /-- The ordinary comment lines directly after a named marker, without their {lit}`--`. -/
  documentation : List String := []
  deriving Repr, BEq, Inhabited

/-- The words of a comment's text after {lit}`--`, split at white space. -/
private def words (text : String) : List String :=
  ((text.split fun character => character.isWhitespace).toList.map toString).filter (· != "")

/-- The name marker whose first word starts with {lit}`name:`. A name is one word with at
most one {lit}`:suffix` word after it; anything else is malformed. -/
private def nameMarker (text first : String) (rest : List String) : MarkerKind :=
  match (if first.length > 5 then (first.drop 5).toString :: rest else rest) with
  | [name] => .named name none
  | [name, suffix] =>
    if suffix.startsWith ":" && suffix.length > 1 then .named name (some (suffix.drop 1).toString)
    else .malformedName text
  | _ => .malformedName text

/-- The marker that a comment's text after {lit}`--` writes, if it writes one. Goose accepts
{lit}`+goose Up` and {lit}`+goose Down` in any case and ignores its other directives. Dbmate
accepts {lit}`migrate:up` and {lit}`migrate:down` with any option words after them. -/
def classifyMarker (text : String) : Option MarkerKind :=
  match words text with
  | first :: rest =>
    if first.startsWith "name:" then some (nameMarker text first rest)
    else if first == "+goose" then
      match rest.map String.toLower with
      | ["up"] => some (.direction .goose .up)
      | ["down"] => some (.direction .goose .down)
      | _ => none
    else match first.toLower with
      | "migrate:up" => some (.direction .dbmate .up)
      | "migrate:down" => some (.direction .dbmate .down)
      | _ => none
  | [] => none

/-- The text of a comment between its {lit}`--` and the end. -/
def lineCommentText (bytes : ByteArray) (comment : SqlComment) : String :=
  (String.fromUTF8? (bytes.extract (comment.start + 2) comment.stop)).getD ""

/-- Whether only spaces precede the byte on its line. -/
def aloneOnLine (bytes : ByteArray) (position : Nat) : Bool := Id.run do
  let mut index := position
  while index > 0 && bytes[index - 1]! != 10 do
    index := index - 1
    if !isSqlSpace bytes[index]! then return false
  return true

/-- Whether the gap between two positions is white space with exactly one newline. -/
private def nextLineOnly (bytes : ByteArray) (start stop : Nat) : Bool :=
  let gap := bytes.extract start stop
  gap.toList.all isSqlSpace && (gap.toList.filter (· == 10)).length == 1

/-- The documentation lines after a marker: the ordinary standalone line comments on the
directly following lines, up to a blank line, a statement or another marker. -/
private def documentationAfter (bytes : ByteArray) (comments : Array SqlComment) (marker : SqlComment) : List String × Nat := Id.run do
  let mut lines := []
  let mut stop := marker.stop
  for comment in comments.filter (·.start > marker.stop) do
    if !comment.isLine || !nextLineOnly bytes stop comment.start || !aloneOnLine bytes comment.start
       || (classifyMarker (lineCommentText bytes comment)).isSome then break
    lines := lines ++ [(lineCommentText bytes comment).dropWhile (· == ' ') |>.toString]
    stop := comment.stop
  return (lines, stop)

/-- The markers of the file that lie outside the contents of every statement, in text order.
{lit}`contents` are the half-open byte ranges of the statements without their trailing comments
({name}`statementContentStop`). -/
def sqlMarkers (bytes : ByteArray) (comments : Array SqlComment) (contents : Array (Nat × Nat)) : Array SqlMarker :=
  comments.filterMap fun comment =>
    if !comment.isLine || !aloneOnLine bytes comment.start
       || contents.any (fun (start, stop) => start ≤ comment.start && comment.start < stop) then none
    else (classifyMarker (lineCommentText bytes comment)).map fun kind =>
      match kind with
      | .named .. => { start := comment.start, stop := comment.stop, kind,
                       documentation := (documentationAfter bytes comments comment).1 }
      | .malformedName _ | .direction .. => { start := comment.start, stop := comment.stop, kind }

/-! Which statements of an SQL file a form selects (ADR 0017, S7): the whole file, one
migration direction, or the named entries of a module. The functions are pure: they read the
file's bytes and the parser's statement ranges, and either select statements or say what is wrong
and where. The statements keep their positions in the whole file. -/

/-- What is wrong with a file selection: a message, and the byte range it concerns in the file
when there is one. A problem without a range concerns the form that selects. -/
structure FileProblem where
  /-- The byte range in the file, if the problem is at a place of it. -/
  range : Option (Nat × Nat) := none
  /-- The message that the user reads. -/
  message : String
  deriving Repr, BEq

/-- An SQL file with the ranges of its statements' contents and its markers. -/
structure FileStructure where
  /-- The file's bytes. -/
  bytes : ByteArray
  /-- The half-open byte range of each statement, without its trailing comments. -/
  statements : Array (Nat × Nat)
  /-- The markers outside the statements. -/
  markers : Array SqlMarker

/-- The structure of the file from its statement ranges, which the parser gives. -/
def FileStructure.ofRanges (bytes : ByteArray) (ranges : Array (Nat × Nat)) : FileStructure :=
  let comments := sqlComments bytes
  let statements := ranges.map fun (start, stop) => (start, statementContentStop bytes comments start stop)
  { bytes, statements, markers := sqlMarkers bytes comments statements }

/-- The statements chosen from a file, by index, and the bytes that a replay of them reads. -/
structure FileSelection where
  /-- The indexes of the chosen statements, in file order. -/
  statements : Array Nat
  /-- The first byte of the text that contains exactly these statements. -/
  replayStart : Nat
  /-- The byte after that text. -/
  replayStop : Nat

/-- The indexes of the statements that start in the byte range. -/
private def statementsIn (structure_ : FileStructure) (start stop : Nat) : Array Nat :=
  (Array.range structure_.statements.size).filter fun index =>
    let begin_ := structure_.statements[index]!.1
    start ≤ begin_ && begin_ < stop

/-- The direction markers with their convention and direction, in file order. -/
private def directionMarkers (structure_ : FileStructure) :
    Array (SqlMarker × MigrationConvention × MigrationDirection) :=
  structure_.markers.filterMap fun marker => match marker.kind with
    | .direction convention direction => some (marker, convention, direction)
    | .named .. | .malformedName _ => none

/-- The whole file as one script. A file with migration directions is refused, because running
both directions together would undo the migration it applies. -/
def selectWholeFile (structure_ : FileStructure) : Except FileProblem FileSelection := do
  if let some (marker, _, _) := (directionMarkers structure_)[0]? then
    throw { range := some (marker.start, marker.stop), message :=
      "the file has migration direction markers; select one direction with (section := \"up\") or (section := \"down\")" }
  return { statements := Array.range structure_.statements.size, replayStart := 0, replayStop := structure_.bytes.size }

/-- The direction named by the section text of a form. -/
def parseSection : String → Except FileProblem MigrationDirection
  | "up" => .ok .up
  | "down" => .ok .down
  | other => .error { message := s!"unknown section \"{other}\"; use \"up\" or \"down\"" }

/-- The statements of one migration direction. Each direction occurs at most once, the two
conventions are not mixed, and nothing but comments and spaces comes before the first
direction. -/
def selectSection (structure_ : FileStructure) (wanted : MigrationDirection) : Except FileProblem FileSelection := do
  let directions := directionMarkers structure_
  let some (first, convention, _) := directions[0]?
    | throw { message := "the file has no migration direction markers; remove the section, or mark the directions with -- +goose Up/Down or -- migrate:up/down" }
  for (marker, other, _) in directions do
    if other != convention then
      throw { range := some (marker.start, marker.stop), message := "the file mixes goose and dbmate direction markers; use one convention" }
  for index in [1:directions.size] do
    let (marker, _, direction) := directions[index]!
    if directions.extract 0 index |>.any (·.2.2 == direction) then
      throw { range := some (marker.start, marker.stop), message := "this migration direction occurs more than once; remove the repeated marker, or keep one marker for each of up and down" }
  if let some (start, stop) := structure_.statements.find? (·.1 < first.start) then
    throw { range := some (start, stop), message := "SQL before the first migration direction marker; only comments may come before it" }
  let some position := directions.findIdx? (·.2.2 == wanted)
    | throw { message := "the file has no marker for the requested migration direction; add the missing marker, or select the direction that the file has" }
  let (marker, _, _) := directions[position]!
  let stop := (directions[position + 1]?.map (·.1.start)).getD structure_.bytes.size
  return { statements := statementsIn structure_ marker.stop stop, replayStart := marker.stop, replayStop := stop }

/-- One named statement of a module: its identifier, the documentation lines after its marker,
the marker's range, and the index of its one statement. -/
structure NamedEntry where
  /-- The Lean identifier that names the definition. -/
  name : String
  /-- The marker with its documentation. -/
  marker : SqlMarker
  /-- The index of the entry's statement. -/
  statement : Nat

/-- The named entries of a file, each marker owning exactly one statement. Direction markers,
duplicate or malformed names, SQL without a name, and empty or multi-statement entries are
errors. A file without markers or statements gives no entries. -/
def selectNamed (structure_ : FileStructure) : Except FileProblem (Array NamedEntry) := do
  if let some (marker, _, _) := (directionMarkers structure_)[0]? then
    throw { range := some (marker.start, marker.stop), message :=
      "a named SQL module cannot have migration direction markers; use sql_file with (section := ...)" }
  let named := structure_.markers.filterMap fun marker => match marker.kind with
    | .named name _ => some (marker, name)
    | .malformedName text => some (marker, s!"?{text}")
    | .direction .. => none
  if let some (start, stop) := structure_.statements.find? (·.1 < (named[0]?.map (·.1.start)).getD structure_.bytes.size) then
    throw { range := some (start, stop), message := "SQL without a name; put a -- name: marker before it" }
  let mut entries := #[]
  for index in [0:named.size] do
    let (marker, name) := named[index]!
    if let .malformedName text := marker.kind then
      throw { range := some (marker.start, marker.stop), message :=
        s!"the name marker \"{text.trimAscii}\" must be -- name: identifier, with an optional :suffix; rewrite the comment in that form" }
    unless isLeanIdentifier name do
      throw { range := some (marker.start, marker.stop), message := s!"the name {name} is not one Lean identifier; rename it to letters, digits and underscores that start with a letter or underscore" }
    if entries.any (·.name == name) then
      throw { range := some (marker.start, marker.stop), message := s!"the name {name} is used by more than one entry; rename one of the markers" }
    let owned := statementsIn structure_ marker.stop ((named[index + 1]?.map (·.1.start)).getD structure_.bytes.size)
    match owned.toList with
    | [statement] => entries := entries.push { name, marker, statement }
    | [] => throw { range := some (marker.start, marker.stop), message := s!"the entry {name} has no SQL statement; add the statement after the marker, or remove the marker" }
    | _ :: (second : Nat) :: _ =>
      let (start, stop) := structure_.statements[second]!
      throw { range := some (start, stop), message := s!"the entry {name} has more than one SQL statement; give each statement its own name" }
  return entries

end Belay.Sqlite
