import Belay.Sqlite.Translation
import Belay.Sqlite.Model
import Lean.Elab.Command

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model Translation

/-- An error at a half-open UTF-8 byte range of the SQL text, with its message. For example,
{lean}`({ start := 7, stop := 11, message := "no such column: nmae" } : Diagnostic)`. -/
structure Diagnostic where
  /-- The first byte of the range. -/
  start : Nat
  /-- The byte after the range. -/
  stop : Nat
  /-- The message that the user reads. -/
  message : String
  deriving Repr, BEq, Inhabited

/-- The folded name that the text of a range writes ({name}`dequote`,
{name}`Identifier.folded`), or {lean}`(none : Option (List UInt8))` for a string literal, which
starts with {lit}`'` and names nothing. -/
def leafName? (bytes : ByteArray) (range : Nat × Nat) : Option (List UInt8) :=
  let text := (String.fromUTF8? (bytes.extract range.1 range.2)).getD ""
  if text.startsWith "'" then none else some (Identifier.ofString (dequote text)).folded

/-- The ranges of the span that write the name, with ASCII case ignored, each range once
({name}`Span.leaves`, {name}`leafName?`). A qualified name, such as {lit}`t.a`, is one name with
a dot ({name}`ExprError.noSuchColumn`): it also matches a leaf that writes the qualifier, a dot
right after it, and a leaf right after the dot that writes the column, and gives the range of
the two leaves and the dot. A name with three parts, such as {lit}`main.t.a`, matches only a leaf
that writes all of it. -/
def nameRanges (bytes : ByteArray) (span : Span) (name : Identifier) : List (Nat × Nat) :=
  let leaves := span.leaves.toList.eraseDups
  let whole := leaves.filter fun leaf => leafName? bytes leaf == some name.folded
  let qualified := leaves.flatMap fun first => leaves.filterMap fun second =>
    let joined := (leafName? bytes first).bind fun qualifier =>
      (leafName? bytes second).map fun column => qualifier ++ [46] ++ column
    if bytes[first.2]? == some 46 && second.1 == first.2 + 1 && joined == some name.folded then
      some (first.1, second.2)
    else none
  (whole ++ qualified).eraseDups

/-- The range of the name in the statement's span when exactly one range writes it
({name}`nameRanges`). When the text writes the name more than once, for example as an alias and
as a column, only the role tells which one the error is about, so the search gives
{lean}`(none : Option (Nat × Nat))`, as it does when the text does not write the name. -/
def nameRange? (bytes : ByteArray) (span : Span) (name : Identifier) : Option (Nat × Nat) :=
  match nameRanges bytes span name with
  | [range] => some range
  | [] | _ :: _ :: _ => none

/-- The range of the statement in the SQL text. -/
def statementRange (item : Located Syntax.Statement) : Nat × Nat := (item.span.start, item.span.stop)

/-! The source range of a byte range of the SQL text in a string literal, so that an error of
the SQL shows at its position in the Lean file. -/

open Lean

/-- The number of bytes before the text in the source of a string literal whose text is the
bytes between its delimiters: 1 for a plain literal without escapes, and {lit}`n + 2` for a raw
literal with {lit}`n` signs {lit}`#`. For any other literal, {lean}`(none : Option Nat)`. For
example, {assert}`openingSize "r#\"a\"#" "a" = some 3`. -/
def openingSize (atom text : String) : Option Nat :=
  if atom == "\"" ++ text ++ "\"" then some 1
  else match atom.toList with
    | 'r' :: rest =>
      let hashes := "".pushn '#' (rest.takeWhile (· == '#')).length
      if atom == "r" ++ hashes ++ "\"" ++ text ++ "\"" ++ hashes then some (hashes.utf8ByteSize + 2) else none
    | [] => none
    | _ :: _ => none

/-- Whether the bytes, read as the content of a raw literal with {lit}`hashes` signs {lit}`#`,
contain the closing delimiter: a quote followed by that many {lit}`#`. -/
def closesRawLiteral (hashes : Nat) : List UInt8 → Bool
  | [] => false
  | byte :: rest => (byte == 34 && rest.take hashes == List.replicate hashes 35) || closesRawLiteral hashes rest

/-- Whether the replacement of the bytes from {lean}`start` to {lean}`stop` of the literal's text
leaves the literal as it is, with the same end and without escapes. A plain literal accepts no quote
and no backslash. A raw literal with {lit}`n` signs {lit}`#` accepts no quote followed by {lit}`n`
signs {lit}`#`, also not when the text after the range completes it. Both accept no carriage return,
because Lean reads the line end in a literal as a line feed. For example, {lit}`"label"` is no
replacement in {lit}`r"..."` and is one in {lit}`r#"..."#`. -/
def replacementKeepsLiteral (atom text : String) (start stop : Nat) (replacement : String) : Bool :=
  let bytes := text.toUTF8
  let spliced := (bytes.extract 0 start ++ replacement.toUTF8 ++ bytes.extract stop bytes.size).toList
  let keepsEnd :=
    if atom.startsWith "\"" then !spliced.contains 34 && !spliced.contains 92
    else !closesRawLiteral ((atom.toList.drop 1).takeWhile (· == '#')).length spliced
  keepsEnd && !replacement.contains '\r'

/-- The source range of a byte range of a string literal's text, when each byte of the text is a
byte of the source: a raw literal with any number of {lit}`#`, or a plain literal without
escapes ({name}`openingSize`). Otherwise the literal's range. A range without bytes covers one
byte. -/
def textRange (literal : Syntax) (text : String) (start stop : Nat) : Syntax :=
  match literal.getPos?, literal.isStrLit? with
  | some position, some _ =>
    match openingSize (literal.getArg 0).getAtomVal text with
    | some opening =>
      let first : String.Pos.Raw := ⟨position.byteIdx + opening + start⟩
      Syntax.atom (.synthetic first ⟨first.byteIdx + max 1 (stop - start)⟩) ""
    | none => literal
  | some _, none | none, some _ | none, none => literal

/-! SQL parameter construction (ADR 0017, S3/S7; ADR 0019, D1), without elaboration.
Inline SQL captures {lit}`$x` as the Lean variable {lit}`x`; file SQL makes it an argument.
Every other parameter is an argument of type {lit}`Value`. This module decides the
arguments, the variables and the value of each parameter number of each statement, or the error
at the parameter that makes the text wrong. {lit}`Belay/Sqlite/Program/ScriptTerms.lean` builds the term. -/

open Translation

/-- Whether dollar parameters capture Lean variables. Inline SQL captures them; SQL files
make every parameter an explicit argument, independent of the caller's local variables. -/
inductive ParameterMode where
  /-- Inline SQL reads {lit}`$name` from the Lean scope. -/
  | inline
  /-- File SQL makes {lit}`$name` an argument, like its other parameters. -/
  | file
  deriving BEq, Inhabited

/-- What gives the value of one parameter: a Lean variable that {lit}`$x` names, or an argument
of the script's function. -/
inductive ParameterSource where
  /-- The Lean variable of the name, written {lit}`$name`. -/
  | variable (name : String)
  /-- The argument of the name: {lit}`:name`, {lit}`@name` and {lit}`#name` give the name
  without the sign, and {lit}`?` and {lit}`?NNN` give {lit}`p` and the number.
  In file mode a dollar name also gives an argument without the sign. -/
  | argument (name : String)
  deriving BEq, Repr, Inhabited

/-- The Lean name of the source: the variable's name or the argument's name. -/
def ParameterSource.name : ParameterSource → String
  | .variable name | .argument name => name

/-- The value of one parameter number of a statement: the source of the parameter that has the
number, or NULL when no parameter of the statement has it, as SQLite binds it. -/
inductive Slot where
  /-- No parameter has the number. -/
  | null
  /-- The parameter of the source has the number. -/
  | source (source : ParameterSource)
  deriving BEq, Repr, Inhabited

/-- The parameters of a script: the argument names in the order of their first appearance, the
variables with the first parameter that names each one, and for each statement the slot of
each number from 1 to its largest number. -/
structure ParameterPlan where
  /-- The names of the arguments of the function, in the order of their first appearance. -/
  arguments : List String := []
  /-- The names of the Lean variables, each with the first {lit}`$` parameter that names it. -/
  variables : List (String × Parameter) := []
  /-- The slots of each statement, item {lit}`n - 1` for number {lit}`n`. -/
  slots : List (List Slot) := []
  deriving Inhabited

/-- Whether the text after the sign {lit}`$` is a Lean identifier of one part, such as
{lit}`x` or {lit}`total'`. For example, {assert}`isLeanIdentifier "a::b" = false`. -/
def isLeanIdentifier (name : String) : Bool :=
  match name.toList with
  | first :: rest => Lean.isIdFirst first && rest.all Lean.isIdRest
  | [] => false

/-- The source of one parameter token. Dollar names capture variables in the default inline
mode and name arguments in file mode; a dollar name that is not one Lean identifier is an
error. Parameter numbers and token signs retain their SQLite meanings in both modes. -/
def parameterSource (parameter : Parameter) (mode : ParameterMode := .inline) : Except Diagnostic ParameterSource :=
  let at_ (message : String) : Diagnostic := { start := parameter.start, stop := parameter.stop, message }
  match parameter.text.toList with
  | '$' :: name =>
    if isLeanIdentifier (String.ofList name) then
      .ok (if mode == .inline then .variable (String.ofList name) else .argument (String.ofList name))
    else .error (at_ (if mode == .inline then
      s!"the parameter {parameter.text} must name a Lean variable, and its name is not a Lean identifier; write a Lean identifier such as $x, or write :name to make an argument"
      else s!"the parameter {parameter.text} cannot name a Lean argument; use a name such as $x, or bind the script with Script.withValues"))
  | '?' :: _ => .ok (.argument s!"p{parameter.number}")
  | _ :: name => .ok (.argument (String.ofList name))
  | [] => .ok (.argument s!"p{parameter.number}")

/-- What makes two parameter tokens one parameter, as SQLite reads them: the number for
{lit}`?` and {lit}`?NNN`, so that {lit}`?` and {lit}`?1` of number 1 are one parameter, and the
text with its sign for a name, so that {lit}`:id` and {lit}`@id` are two parameters. For
example, the key of {lit}`?` of number 3 is {lit}`?3`. -/
def parameterKey (parameter : Parameter) : String :=
  if parameter.text.startsWith "?" then s!"?{parameter.number}" else parameter.text

/-- The plan so far while the parameters are read in text order: the plan, and the first
parameter that gives each Lean name with its source. -/
structure PlanState where
  /-- The plan so far; the slots are those of the statements read so far. -/
  plan : ParameterPlan := {}
  /-- Each Lean name with the first parameter that gives it. -/
  names : List (String × Parameter) := []

/-- Add one parameter of a statement to the state, with the sources of the earlier parameters of
the statement by number, or the error at the parameter: two parameters
({name}`parameterKey`) that give one Lean name, such as {lit}`:id` and {lit}`@id`, and two
parameters of one statement with one number, such as {lit}`$x` and {lit}`?1`. The mode changes
only whether a dollar name captures a variable or gives an argument. -/
def addParameter (state : PlanState) (numbers : List (Nat × Parameter × ParameterSource))
    (parameter : Parameter) (mode : ParameterMode := .inline) :
    Except Diagnostic (PlanState × List (Nat × Parameter × ParameterSource)) := do
  let source ← parameterSource parameter mode
  let at_ (message : String) : Diagnostic := { start := parameter.start, stop := parameter.stop, message }
  let state ← match state.names.lookup source.name with
    | some first =>
      if parameterKey first == parameterKey parameter then pure state
      else throw (at_ s!"the parameters {first.text} and {parameter.text} both give the Lean name {source.name}; rename one of them")
    | none =>
      let plan := match source with
        | .variable name => { state.plan with variables := state.plan.variables ++ [(name, parameter)] }
        | .argument name => { state.plan with arguments := state.plan.arguments ++ [name] }
      pure { plan, names := state.names ++ [(source.name, parameter)] }
  match numbers.lookup parameter.number with
  | some (first, earlier) =>
    if parameterKey first == parameterKey parameter then return (state, numbers)
    throw (at_ s!"SQLite gives the parameters {first.text} and {parameter.text} of this statement one number, {parameter.number}, and a number holds one value, but they give two Lean names, {earlier.name} and {source.name}; write one parameter for both, or give ?{parameter.number} another number")
  | none => return (state, numbers ++ [(parameter.number, parameter, source)])

/-- The slots of a statement from the sources of its numbers: one slot for each number from 1
to the largest one. -/
def statementSlots (numbers : List (Nat × Parameter × ParameterSource)) : List Slot :=
  let largest := numbers.foldl (fun largest item => max largest item.1) 0
  (List.range largest).map fun index => match numbers.lookup (index + 1) with
    | some (_, source) => .source source
    | none => .null

/-- The plan of the parameters of the statements, each with its parameter tokens in text order,
or the error of the first parameter in text order that makes the text wrong. For example, in
{lit}`SELECT :a, ?3`, the arguments are {lit}`a` and {lit}`p3`, and the slots are {lit}`a`,
NULL and {lit}`p3`. The default inline mode captures dollar parameters; file mode makes them
arguments without changing their SQLite identity or number. -/
def planParameters (statements : List (List Parameter)) (mode : ParameterMode := .inline) :
    Except Diagnostic ParameterPlan := do
  let mut state : PlanState := {}
  let mut slots : List (List Slot) := []
  for parameters in statements do
    let mut numbers : List (Nat × Parameter × ParameterSource) := []
    for parameter in parameters do
      (state, numbers) ← addParameter state numbers parameter mode
    slots := slots ++ [statementSlots numbers]
  return { state.plan with slots }

end Belay.Sqlite

/-! Warnings about results that depend on an order which SQLite does not promise (the editor
task, part 2a). Two diagnostics exist, and each context gives one of them:

- The evidence warning, from a context that runs its statements ({lit}`db!` and {lit}`#sql`).
  The model gives {name}`Belay.Sqlite.Model.Output.oneOf` for a statement with several permitted
  results, and the warning names the number of results and, when the statement has {lit}`LIMIT` or
  {lit}`OFFSET`, that dependence. A statement with one result, or with equal results, gets none.
- The risk warning, from a context that does not run its statements ({lit}`sql` and
  {lit}`sql!`). It looks at the syntax only: a query with {lit}`LIMIT` or {lit}`OFFSET`, no
  {lit}`ORDER BY` and a source of rows. It says that the selection may depend on the order, not
  that the results differ, because nothing evaluated the query. A query that always gives one row,
  such as an aggregate, can still get it; turn the warnings off then.

Both {lit}`INSERT ... SELECT` and {lit}`CREATE TABLE ... AS SELECT` get the risk warning in
every context. The same completion reply can accompany different stored rows.
{lit}`orderRunWarnings` adds this warning to the evidence of a run.

A warning never changes the term, the success of the elaboration or a proof obligation. The option
{lit}`sql.orderWarnings` turns both off. -/

/-- Warn about results that depend on an order that SQLite does not promise. Set false to
silence both the warning of a run that found several permitted results and the warning of a query
that may depend on the order. Elaboration is the same with either value. -/
register_option sql.orderWarnings : Bool := {
  defValue := true
  descr := "warn about SQL results that depend on an order that SQLite does not promise" }

namespace Belay.Sqlite

open Lean Elab Term Belay.Sqlite.Model Translation

/-- Whether the statement returns or stores query rows selected with
{lit}`LIMIT` or {lit}`OFFSET`. -/
def takesRowsByLimit : Syntax.Statement → Bool
  | .createTableAs _ none .. => false
  | .createTableAs _ (some { limit, offset, .. }) ..
  | .select (limit := limit) (offset := offset) .. | .insertSelect (source := { limit, offset, .. }) .. =>
    limit.isSome || offset.isSome
  | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .rollback | .insert .. | .update .. | .delete .. | .pragma ..
  | .createTrigger .. | .dropTrigger .. => false

/-- Whether a query with the given clauses reads rows from a source or from a compound query, takes
rows with {lit}`LIMIT` or {lit}`OFFSET` and has no {lit}`ORDER BY`. The clauses are those of a
{lit}`SELECT` statement, the source of {lit}`INSERT ... SELECT` ({name}`Syntax.SelectBody`) or
the source of {lit}`CREATE TABLE ... AS SELECT` ({name}`Syntax.Subquery`). For example, the clauses of {lit}`SELECT a FROM t LIMIT 1` are, and those
of {lit}`SELECT 1 LIMIT 1` are not. -/
def clausesLimitWithoutOrder (limit offset : Option Syntax.Expr) (orderBy : List Syntax.OrderTerm)
    (source : Option Syntax.TableReference) (compound : Option Syntax.Compound) : Bool :=
  (limit.isSome || offset.isSome) && orderBy.isEmpty && (source.isSome || compound.isSome)

/-- Whether the statement returns or stores query rows selected with
{lit}`LIMIT` or {lit}`OFFSET`, has no {lit}`ORDER BY` and reads rows from a source or from a compound
query ({name}`clausesLimitWithoutOrder`). For example, {lit}`SELECT a FROM t LIMIT 1` and
{lit}`INSERT INTO s SELECT a FROM t LIMIT 1` are, and {lit}`SELECT 1 LIMIT 1` is not. -/
def limitsWithoutOrder : Syntax.Statement → Bool
  | .createTableAs _ none .. => false
  | .createTableAs _ (some { source, orderBy, limit, offset, compound, .. }) ..
  | .select (source := source) (orderBy := orderBy) (limit := limit) (offset := offset) (compound := compound) ..
  | .insertSelect (source := { source, orderBy, limit, offset, compound, .. }) .. =>
    clausesLimitWithoutOrder limit offset orderBy source compound
  | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .rollback | .insert .. | .update .. | .delete .. | .pragma ..
  | .createTrigger .. | .dropTrigger .. => false

/-- Whether the statement can store query rows, for example with
{lit}`CREATE TABLE backup AS SELECT * FROM t`. -/
def insertsQueryRows : Syntax.Statement → Bool
  | .insertSelect .. | .createTableAs .. => true
  | .select .. | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .rollback | .insert .. | .update .. | .delete .. | .pragma ..
  | .createTrigger .. | .dropTrigger .. => false

/-- The risk warning of a query or a write that uses it. For example, the rows
stored by {lit}`CREATE TABLE IF NOT EXISTS` can depend on the order if the table is new. -/
def orderRiskMessage (statement : Syntax.Statement) : String :=
  let (subject, rows) :=
    if statement matches .createTableAs .. then
      ("this statement uses a query that", "the rows in the table if created")
    else if insertsQueryRows statement then
      ("this statement inserts the rows of a query that", "the rows that it inserts")
    else ("this query", "the rows that it selects")
  s!"{subject} takes rows with LIMIT or OFFSET and has no ORDER BY, so {rows} may depend on an order " ++
    "that SQLite does not promise; add an ORDER BY with a unique order. " ++
    "This warning does not run the query, so the results may be equal"

/-- The text of the evidence warning for a statement with the given number of permitted results:
it names the dependence on {lit}`LIMIT` or {lit}`OFFSET` when the statement has one. -/
def orderEvidenceMessage (statement : Syntax.Statement) (alternatives : Nat) : String :=
  let cause := if takesRowsByLimit statement then "the rows that LIMIT or OFFSET select" else "the rows"
  s!"SQLite may give {alternatives} different results for this statement, because {cause} depend " ++
    "on an order that SQLite does not promise; add an ORDER BY with a unique order"

/-- The risk warning of a statement, at the statement ({name}`statementRange`). -/
def orderRiskDiagnostic (item : Located Syntax.Statement) : Diagnostic :=
  let (start, stop) := statementRange item
  { start, stop, message := orderRiskMessage item.value }

/-- The risk warnings of the statements, each at its statement. -/
def orderRiskWarnings (items : List (Located Syntax.Statement)) : List Diagnostic :=
  (items.filter (limitsWithoutOrder ·.value)).map orderRiskDiagnostic

/-- The number of results of an output with several listed permitted results. An output
{name}`Output.permitted` gives one result and does not list the others, so it gives none. -/
def permittedResults? : Output → Option Nat
  | .oneOf results => some results.length
  | .rows _ | .done _ | .error _ | .unmodeled _ | .permitted _ => none

/-- The evidence warnings of the statements that ran, each at its statement. The outputs pair with
the statements by position; a statement that did not run has no output and gets none. -/
def orderEvidenceWarnings (items : List (Located Syntax.Statement)) (outputs : List Output) : List Diagnostic :=
  (items.zip outputs).filterMap fun (item, output) =>
    (permittedResults? output).map fun alternatives =>
      let (start, stop) := statementRange item
      { start, stop, message := orderEvidenceMessage item.value alternatives }

/-- The warnings of a context that runs its statements: the evidence of the statements with several
permitted results ({name}`orderEvidenceWarnings`), and the risk of a write from a query that
takes rows by {lit}`LIMIT` without {lit}`ORDER BY`. A successful table creation
reports completion. A successful insert reports completion or {lit}`RETURNING` rows.
Neither report lists the alternative writes ({name}`insertsQueryRows`). -/
def orderRunWarnings (items : List (Located Syntax.Statement)) (outputs : List Output) : List Diagnostic :=
  orderEvidenceWarnings items outputs ++
    (items.filter fun item => insertsQueryRows item.value && limitsWithoutOrder item.value).map orderRiskDiagnostic

/-- Log the warnings at their ranges of the literal's text, unless the option
{lit}`sql.orderWarnings` is false. -/
def logOrderWarnings (literal : Syntax) (text : String) (warnings : List Diagnostic) : TermElabM Unit := do
  if sql.orderWarnings.get (← getOptions) then
    for warning in warnings do
      logWarningAt (textRange literal text warning.start warning.stop) warning.message

/-! {lit}`#sql_parse "SQL"` parses the SQL text with SQLite's grammar while the file elaborates
(ADR 0017, S1, prototype 1). It shows the number of commands, or an error at the position in
the text where SQLite's grammar rejects it. -/

open Lean Elab Command

/-- {lit}`#sql_parse "SQL"`: parse the SQL text with the grammar of SQLite 3.51.0 and show the
number of commands, or SQLite's grammar error at its position. -/
syntax (name := sqlParse) "#sql_parse " str : command

/-- The number of commands of a parse tree: its {lit}`ecmd` nodes that are more than an empty
statement's {lit}`;`, with or without {lit}`EXPLAIN` before them. -/
def commandCount (nodes : Array ParseNode) : Nat :=
  (nodes.filter fun node => node.symbol == "ecmd" && node.children.size ≥ 2).size

/-- Parse the literal's text and show the result at the command or the error's position. -/
@[command_elab sqlParse]
def elabSqlParse : CommandElab := fun command => do
  let literal := command[1]
  let some text := literal.isStrLit? | throwUnsupportedSyntax
  match ← liftIO (parseSql Release.default text.toUTF8) with
  | .parsed nodes _ => logInfo m!"SQLite's grammar accepts {commandCount nodes} commands"
  | .inputError offset =>
    logErrorAt (textRange literal text offset (offset + 1))
      m!"SQLite's grammar rejects the SQL here; correct the SQL at this position"
  | .resourceLimit _ =>
    logErrorAt literal
      m!"The SQL exceeds the parser's limits of 1 MiB of input and 200,000 syntax-tree nodes; split it"

end Belay.Sqlite
