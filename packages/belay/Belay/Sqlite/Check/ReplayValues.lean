import Belay.Sqlite.Program.Script

set_option doc.verso true

/-! SQL spellings for replay values. Text that a string literal keeps in the shell is a string literal,
for example {lit}`'a'`; other text is encoded through a hexadecimal BLOB cast, so NULs and
arbitrary bytes survive without changing the value's storage class. -/

namespace Belay.Sqlite.Replay

open Belay.Sqlite.Model

/-- Decode the ASCII output of the model's numeric and hexadecimal formatters. -/
private def ascii (bytes : List UInt8) : String :=
  String.ofList (bytes.map fun byte => Char.ofNat byte.toNat)

/-- A BLOB literal preserving every byte, including an empty BLOB. -/
def blobLiteral (bytes : List UInt8) : String :=
  "X'" ++ ascii (Resolved.hexValue (.blob bytes)).textBytes ++ "'"

/-- The SQL string literal of a text, for example {lit}`'a''b'` for the text {lit}`a'b`: the
text's characters with each quote doubled. It is none when the bytes are not UTF-8, hold a
NUL byte, which a literal cannot hold, or hold a carriage return: the {lit}`sqlite3` shell reads a
script by lines and gives a CR LF inside a literal as LF alone. -/
def textLiteral (bytes : List UInt8) : Option String := do
  guard (!bytes.contains 0 && !bytes.contains 13)
  let text ← String.fromUTF8? ⟨bytes.toArray⟩
  return "'" ++ text.replace "'" "''" ++ "'"

/-- An SQL value expression that preserves the supplied storage class and bytes. Text is its
string literal ({name}`textLiteral`) when it has one, and otherwise a CAST from a BLOB.
Out-of-range integers and NaN have no native SQLite value
and return none. REAL spelling reuses the model's formatter and checks its parsed bits;
a spelling that loses signed zero is refused. Construction validation checks stored values. -/
def valueLiteral : Value → Option String
  | .null => some "NULL"
  | .integer value => if fitsInt64Range value then some (toString value) else none
  | .real bits =>
    if (Float.ofBits bits).isNaN then none else
      let text := ascii (Resolved.quoteReal (Float.ofBits bits))
      if (literalDefault (.numeric text)).toOption == some (.real bits) then some text else none
  | .text bytes => some ((textLiteral bytes).getD ("CAST(" ++ blobLiteral bytes ++ " AS TEXT)"))
  | .blob bytes => some (blobLiteral bytes)

/-- A quoted SQL identifier whose UTF-8 bytes round-trip unchanged. Names that cannot be
represented by Lean's UTF-8 strings return none rather than silently replacing bytes. -/
def identifier (name : Identifier) : Option String :=
  if name.text.toUTF8.toList != name.bytes then none
  else some ("\"" ++ name.text.replace "\"" "\"\"" ++ "\"")

/-! Render stored syntax expressions for view and trigger SQL.
Replay validates the reconstructed database before it reports a counterexample. -/

/-- A parenthesized SQL expression with two operands. Parentheses preserve the syntax tree when
operators have different precedence. -/
def binarySql (op left right : String) : String := "(" ++ left ++ " " ++ op ++ " " ++ right ++ ")"

/-- The SQL token for a comparison in a catalog expression. For example, equality prints as {lit}`=`. -/
def comparisonSql : Comparison → String
  | .eq => "="
  | .ne => "<>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .is => "IS"
  | .isNot => "IS NOT"

/-- The SQL token for the arithmetic operation in a stored expression. -/
def arithmeticSql : ArithmeticOperator → String
  | .add => "+"
  | .subtract => "-"
  | .multiply => "*"
  | .divide => "/"
  | .remainder => "%"

/-- The identifier with its original quote kind. Views retain this distinction because SQLite
resolves a double-quoted identifier differently from an unquoted one. -/
private def quotedName (name : Identifier) (kind : Syntax.QuoteKind) : Option String := do
  let quoted ← identifier name
  match kind with
  | .double => return quoted
  | .none => return name.text
  | .backtick => return "`" ++ name.text.replace "`" "``" ++ "`"
  | .bracket => guard (!name.text.contains ']'); return "[" ++ name.text ++ "]"
  | .single => textLiteral name.bytes

/-- Print the pairs of WHEN and THEN expressions followed by the optional ELSE expression. -/
private def caseArms : List String → String
  | [] => ""
  | [last] => " ELSE " ++ last
  | condition :: result :: rest => " WHEN " ++ condition ++ " THEN " ++ result ++ caseArms rest

/-- Print a stored syntax expression, using the caller's SQL for each subquery position.
For example, a view supplies its list of subqueries, and a trigger with no subqueries
supplies a lookup that always fails. Unrepresentable literals give no SQL. -/
partial def syntaxExprSql (query : Nat → Option String) : Syntax.Expr → Option String
  | .null => some "NULL"
  | .numeric text | .currentTime text => some text
  | .string bytes => textLiteral bytes
  | .blob bytes => some (blobLiteral bytes)
  | .parameter n => some ("?" ++ toString n)
  | .identifier name quote => quotedName name quote
  | .qualified source column schema => do
    let qualifier ← schema.mapM identifier
    return (qualifier.map (· ++ ".")).getD "" ++ (← identifier source) ++ "." ++ (← identifier column)
  | .negate e => return "(-" ++ (← syntaxExprSql query e) ++ ")"
  | .positive e => return "(+" ++ (← syntaxExprSql query e) ++ ")"
  | .not e => return "(NOT " ++ (← syntaxExprSql query e) ++ ")"
  | .isNull e negated => return "(" ++ (← syntaxExprSql query e) ++ (if negated then " IS NOT NULL)" else " IS NULL)")
  | .compare op a b => return binarySql (comparisonSql op) (← syntaxExprSql query a) (← syntaxExprSql query b)
  | .arithmetic op a b => return binarySql (arithmeticSql op) (← syntaxExprSql query a) (← syntaxExprSql query b)
  | .and a b => return binarySql "AND" (← syntaxExprSql query a) (← syntaxExprSql query b)
  | .or a b => return binarySql "OR" (← syntaxExprSql query a) (← syntaxExprSql query b)
  | .concatenate a b => return binarySql "||" (← syntaxExprSql query a) (← syntaxExprSql query b)
  | .callStar name => return (← identifier (Identifier.ofString name)) ++ "(*)"
  | .call name args => do
    let arguments ← args.mapM (syntaxExprSql query)
    if (name == "->" || name == "->>") then
      let [a, b] := arguments | none
      return binarySql name a b
    return (← identifier (Identifier.ofString name)) ++ "(" ++ String.intercalate ", " arguments ++ ")"
  | .cast e typeName => return "CAST(" ++ (← syntaxExprSql query e) ++ " AS " ++ typeName ++ ")"
  | .collate e name => return "(" ++ (← syntaxExprSql query e) ++ " COLLATE " ++ (← identifier name) ++ ")"
  | .exists n => return "EXISTS (" ++ (← query n) ++ ")"
  | .subquery n => return "(" ++ (← query n) ++ ")"
  | .inQuery e n negated => do
    return binarySql (if negated then "NOT IN" else "IN") (← syntaxExprSql query e) ("(" ++ (← query n) ++ ")")
  | .inList e args negated => do
    let items ← args.mapM (syntaxExprSql query)
    return binarySql (if negated then "NOT IN" else "IN") (← syntaxExprSql query e) ("(" ++ String.intercalate ", " items ++ ")")
  | .between e lo hi negated => do
    return "(" ++ (← syntaxExprSql query e) ++ (if negated then " NOT BETWEEN " else " BETWEEN ") ++
      (← syntaxExprSql query lo) ++ " AND " ++ (← syntaxExprSql query hi) ++ ")"
  | .caseOf args base => do
    let parts ← args.mapM (syntaxExprSql query)
    if base then
      let first :: rest := parts | none
      return "CASE " ++ first ++ caseArms rest ++ " END"
    return "CASE" ++ caseArms parts ++ " END"
  | .raise kind message => do
    let action := match kind with
      | .ignore => "IGNORE" | .rollback => "ROLLBACK" | .abort => "ABORT" | .fail => "FAIL"
    let value ← message.mapM (syntaxExprSql query)
    return "RAISE(" ++ action ++ (value.map (", " ++ ·)).getD "" ++ ")"

/-! Recover operator and function spellings for resolved catalog expressions.
Replay validates the reconstructed database before it reports a counterexample. -/

/-- The SQL spelling of a resolved JSON function. The two arrow functions are infix operators. -/
def jsonFunctionSql : Resolved.JsonFunction → String
  | .extract => "json_extract"
  | .arrowJson => "->"
  | .arrowValue => "->>"
  | .typeName => "json_type"
  | .valid => "json_valid"
  | .arrayLength => "json_array_length"
  | .json => "json"
  | .quote => "json_quote"
  | .array => "json_array"
  | .object => "json_object"
  | .set => "json_set"
  | .insert => "json_insert"
  | .replace => "json_replace"
  | .remove => "json_remove"
  | .patch => "json_patch"
  | .pretty => "json_pretty"
  | .errorPosition => "json_error_position"
  | .jsonb => "jsonb"
  | .jsonbExtract => "jsonb_extract"
  | .jsonbArray => "jsonb_array"
  | .jsonbObject => "jsonb_object"
  | .jsonbSet => "jsonb_set"
  | .jsonbInsert => "jsonb_insert"
  | .jsonbReplace => "jsonb_replace"
  | .jsonbRemove => "jsonb_remove"
  | .jsonbPatch => "jsonb_patch"

/-- The SQL spelling of a resolved scalar function and the collation required on its first argument. -/
def scalarFunctionSql : Resolved.ScalarFunction → String × Option Collation
  | .typeof => ("typeof", none)
  | .length => ("length", none)
  | .octetLength => ("octet_length", none)
  | .abs => ("abs", none)
  | .sign => ("sign", none)
  | .zeroblob => ("zeroblob", none)
  | .iif => ("iif", none)
  | .nullif coll => ("nullif", some coll)
  | .min coll => ("min", some coll)
  | .max coll => ("max", some coll)
  | .like => ("like", none)
  | .glob => ("glob", none)
  | .lower => ("lower", none)
  | .upper => ("upper", none)
  | .substr => ("substr", none)
  | .instr => ("instr", none)
  | .replace => ("replace", none)
  | .trim .leading => ("ltrim", none)
  | .trim .trailing => ("rtrim", none)
  | .trim .both => ("trim", none)
  | .hex => ("hex", none)
  | .unhex => ("unhex", none)
  | .quote => ("quote", none)
  | .unistrQuote => ("unistr_quote", none)
  | .char => ("char", none)
  | .unicode => ("unicode", none)
  | .unistr => ("unistr", none)
  | .pipes => ("||", none)
  | .concat => ("concat", none)
  | .concatWs => ("concat_ws", none)
  | .round => ("round", none)
  | .floor => ("floor", none)
  | .ceil => ("ceil", none)
  | .trunc => ("trunc", none)
  | .sqrt => ("sqrt", none)
  | .pi => ("pi", none)
  | .degrees => ("degrees", none)
  | .radians => ("radians", none)
  | .mod => ("mod", none)
  | .printf => ("printf", none)

/-! Print expressions whose column positions have been resolved against a table.
Replay validates the reconstructed database before it reports a counterexample. -/

/-- Render a resolved call or infix operator with its arguments. -/
private def callSql (name : String) (args : List String) : Option String := do
  if ["||", "->", "->>"].contains name then
    let [a, b] := args | none
    return binarySql name a b
  return name ++ "(" ++ String.intercalate ", " args ++ ")"

/-- A stored comparison's collation must survive reading the printed expression back. -/
private def collated (value : String) (collation : Collation) : String :=
  "(" ++ value ++ " COLLATE " ++ collation.sqlName ++ ")"

/-- A local column reference. Backticks preserve the exact spelling for later DDL diagnostics.
A double-quoted reference reproduces a catalog that recorded a non-exact name. -/
def columnReferenceSql (table : CatalogTable) (position : Nat) : Option String := do
  let name := (← table.columns[position]?).name
  let quoted ← identifier name
  if table.exactNames then
    return "`" ++ name.text.replace "`" "``" ++ "`"
  return quoted

/-- Propose SQL for an expression over one catalog table. Resolve column positions against its actual
columns. A subquery or aggregate slot has no source in a generated column, CHECK or index.
The caller checks the reconstruction against the original catalog. -/
partial def resolvedExprSql (table : CatalogTable) : Resolved.Expr → Option String
  | .column position => columnReferenceSql table position
  | .literal value => valueLiteral value
  | .compare op _ a b coll => do
    return binarySql (comparisonSql op) (collated (← resolvedExprSql table a) coll) (← resolvedExprSql table b)
  | .and a b => return binarySql "AND" (← resolvedExprSql table a) (← resolvedExprSql table b)
  | .or a b => return binarySql "OR" (← resolvedExprSql table a) (← resolvedExprSql table b)
  | .not e => return "(NOT " ++ (← resolvedExprSql table e) ++ ")"
  | .isNull e negated => return "(" ++ (← resolvedExprSql table e) ++ (if negated then " IS NOT NULL)" else " IS NULL)")
  | .arithmetic op a b => return binarySql (arithmeticSql op) (← resolvedExprSql table a) (← resolvedExprSql table b)
  | .cast affinity e => do
    let kind := match affinity with
      | .integer => "INTEGER" | .real => "REAL" | .text => "TEXT" | .blob => "BLOB" | .numeric => "NUMERIC"
    return "CAST(" ++ (← resolvedExprSql table e) ++ " AS " ++ kind ++ ")"
  | .coalesce a b => do callSql "coalesce" [← resolvedExprSql table a, ← resolvedExprSql table b]
  | .now keyword => some (match keyword with
    | .date => "CURRENT_DATE" | .time => "CURRENT_TIME" | .timestamp => "CURRENT_TIMESTAMP")
  | .parameter n => some ("?" ++ toString n)
  | .counter k => some (match k with
    | .changes => "changes()" | .totalChanges => "total_changes()" | .lastInsertRowid => "last_insert_rowid()")
  | .json f args => do callSql (jsonFunctionSql f) (← args.toList.mapM (resolvedExprSql table))
  | .date f args => do
    let name := match f with
      | .date => "date" | .time => "time" | .datetime => "datetime" | .julianday => "julianday"
      | .unixepoch => "unixepoch" | .strftime => "strftime"
    callSql name (← args.toList.mapM (resolvedExprSql table))
  | .scalar f args => do
    let rendered ← args.toList.mapM (resolvedExprSql table)
    let (spelling, collation) := scalarFunctionSql f
    let arguments := match collation, rendered with
      | some coll, first :: rest => collated first coll :: rest
      | none, items => items
      | some _, [] => []
    callSql spelling arguments
  | .inList e args _ coll negated => do
    let items ← args.toList.mapM (resolvedExprSql table)
    return binarySql (if negated then "NOT IN" else "IN") (collated (← resolvedExprSql table e) coll)
      ("(" ++ String.intercalate ", " items ++ ")")
  | .exists _ | .subquery _ | .inQuery .. | .aggregateValue _ => none

end Belay.Sqlite.Replay
