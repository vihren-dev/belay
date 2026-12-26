import Belay.Sqlite.Frontend.Grammar.Constraints

set_option doc.verso true

/-! Column definitions and their constraints. The port of {lit}`column_constraint` and
{lit}`column_definition` of {lit}`belay/sqlite/syntax_definitions.py`. -/

namespace Belay.Sqlite.Translation

open Belay.Sqlite.Model

/-- A {lit}`DEFAULT` constraint's value with its text. -/
def defaultConstraint (tree : SqlTree) (node : ParseNode) (value : Located Syntax.Expr) : Located Syntax.ColumnConstraint :=
  let text : Span := if tree.symbols node == ["DEFAULT", "LP", "expr", "RP"] then
      -- SQLite trims whitespace between the parentheses and retains comments.
      let parts := tree.children node
      let raw := tree.slice parts[1]!.stop parts[3]!.start
      let start := parts[1]!.stop + (raw.toList.takeWhile sqliteSpace).length
      { start, stop := start + (trimSpace raw).utf8ByteSize }
    else { value.span with parts := #[] }
  composite (.default value.value (tree.slice text.start text.stop)) node.start node.stop #[value.span, text]

/-- The refusal of a column constraint that the translation does not map. -/
def unsupportedConstraint : String :=
  "Unsupported column constraint; use NOT NULL, PRIMARY KEY, UNIQUE, COLLATE, CHECK, REFERENCES or DEFAULT with a literal, NOT TRUE, NOT FALSE, a time keyword or (datetime('now'))"

/-- A column constraint: NOT NULL, PRIMARY KEY with its sort order and AUTOINCREMENT flag,
UNIQUE, each with its ON
CONFLICT algorithm, COLLATE, CHECK with the label of the constraint name in effect, REFERENCES,
AS for a generated column, and DEFAULT with a literal, a parenthesized literal,
a negated boolean, {lit}`DEFAULT (datetime('now'))` or {lit}`DEFAULT (?)`. Preserve the source text inside the outer parentheses. -/
def columnConstraint (tree : SqlTree) (node : ParseNode) (current : Option String) :
    TranslateM (Located Syntax.ColumnConstraint) := do
  let parts := tree.children node
  match tree.symbols node with
  | ["CHECK", "LP", "expr", "RP"] => check tree node parts current (.check · · ·)
  | ["REFERENCES", "nm", "eidlist_opt", "refargs"] => references tree node parts
  | ["AS", "generated"] => generated tree node parts[1]!
  | ["NOT", "NULL", "onconf"] =>
    let algorithm ← constraintAlgorithm tree parts[2]!
    return composite (.notNull algorithm.value) node.start node.stop #[algorithm.span]
  | ["PRIMARY", "KEY", "sortorder", "onconf", "autoinc"] =>
    let autoIncrement := !parts[4]!.children.isEmpty
    let algorithm ← constraintAlgorithm tree parts[3]!
    return composite (.primaryKey (tree.symbols parts[2]! == ["DESC"]) algorithm.value autoIncrement) node.start node.stop
      #[spanOf parts[2]!, algorithm.span, spanOf parts[4]!]
  | ["UNIQUE", "onconf"] =>
    let algorithm ← constraintAlgorithm tree parts[1]!
    return composite (.unique algorithm.value) node.start node.stop #[algorithm.span]
  | ["COLLATE", "ID"] | ["COLLATE", "STRING"] =>
    let collation ← identifierName tree parts[1]!
    return composite (.collate collation.value) node.start node.stop #[collation.span]
  | ["DEFAULT", "scantok", "term"] => return defaultConstraint tree node (← term tree parts[2]!)
  | ["DEFAULT", "MINUS", "scantok", "term"] | ["DEFAULT", "PLUS", "scantok", "term"] =>
    let operand ← term tree parts[3]!
    let value := if parts[1]!.symbol == "MINUS" then Syntax.Expr.negate operand.value else .positive operand.value
    return defaultConstraint tree node (composite value parts[1]!.start parts[3]!.stop #[operand.span])
  | ["DEFAULT", "scantok", "ID"] => return defaultConstraint tree node (identifier tree parts[2]!)
  | ["DEFAULT", "LP", "expr", "RP"] =>
    -- Bare DEFAULT names can denote text. Parenthesized names must be boolean literals.
    let inner := parts[2]!
    match tree.symbols inner with
    | ["term"] | ["VARIABLE"] => return defaultConstraint tree node (← expression tree inner)
    | ["NOT", "expr"] | ["ID", "LP", "distinct", "exprlist", "RP"] =>
      let value ← queryExpression tree inner
      if (expressionDefaultForm value.value).isSome then return defaultConstraint tree node value
    | ["ID"] =>
      let value := identifier tree (tree.children inner)[0]!
      if let .identifier name .none := value.value then
        if booleanKeywordName name then return defaultConstraint tree node value
    | ["MINUS", "expr"] | ["PLUS", "expr"] =>
      if tree.symbols (tree.children inner)[1]! == ["term"] then
        let value ← expression tree inner
        match value.value with
        | .positive (.numeric _) | .negate (.numeric _) => return defaultConstraint tree node value
        | _ => pure ()
    | _ => pure ()
    unsupported node unsupportedConstraint
  | _ => unsupported node unsupportedConstraint

/-- A column's name, its declared type text as SQLite's tokens leave it, and its constraints,
with the constraint name in effect after them. {lit}`CONSTRAINT name` maps to no constraint, as
it only labels later CHECK constraints. -/
def columnDefinition (tree : SqlTree) (column constraints : ParseNode) :
    TranslateM (Located Syntax.ColumnDefinition × Option String) := do
  let parts ← require tree column ["nm", "typetoken"]
  let typeToken := parts[1]!
  let declared := if typeToken.children.isEmpty then none else some (dequote (declaredType (tree.text typeToken)))
  let mut items : Array (Located Syntax.ColumnConstraint) := #[]
  let mut current : Option String := none
  for item in ← leftList tree constraints [(2, ["carglist", "ccons"])] do
    let constraint := last item
    let constraintParts := tree.children constraint
    match tree.symbols constraint with
    | ["CONSTRAINT", "nm"] => current := some (constraintName tree constraintParts[1]!)
    | ["defer_subclause"] => items := items.push (deferral tree constraintParts[0]! .deferral)
    | _ => items := items.push (← columnConstraint tree constraint current)
  let columnName ← identifierName tree parts[0]!
  let listed := sequence items constraints.start constraints.stop
  let definition := composite { name := columnName.value, declaredType := declared, constraints := listed.value }
    column.start constraints.stop #[columnName.span, spanOf typeToken, listed.span]
  return (definition, current)

end Belay.Sqlite.Translation
