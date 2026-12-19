module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import Belay.Sqlite.Model.Resolution.Select.JoinUsing

public section

set_option doc.verso true

/-! What resolution knows of the subqueries of a statement while it resolves the query around
them (ADR 0018, D1). Resolution handles a subquery before the query around it, because the
query needs the affinity and the collation of the subquery's result column. -/

namespace Belay.Sqlite.Model

/-- A resolved subquery as the query around it sees it: the query around it, its number of
result columns, the affinity, FLEXNUM flag, collations and declared-type origin
of its first result column, the lowest cell position that it or a subquery inside it reads, which is
below its own cells when it reads a cell of a query around it, and whether {lit}`IN` and a scalar
subquery would read the column of a derived table. For a compound {lit}`SELECT` the first
column is that of its right-most term, except SQLite's ORDER BY COLLATE rewrite
(ADR 0019, D3). A FROM source also records every derived column in {lit}`source`. -/
structure SubqueryShape where
  /-- The index of the subquery around it, or none for the statement's query. -/
  parent : Option Nat
  /-- The number of result columns. -/
  columns : Nat
  /-- The affinity of the first result column: a scalar subquery has it
  ({lit}`sqlite3ExprAffinity`). -/
  affinity : Option Affinity
  /-- The declared-type origin of the first result expression, or none when it
  has no column origin. A compound follows its right-most term. -/
  originType : Option String := none
  /-- Whether the first expression has SQLite's FLEXNUM metadata. False for
  ordinary physical columns; inherited query columns can retain it. -/
  flexibleNumeric : Bool := false
  /-- The explicit collation of the first result column. -/
  explicitCollation : Option Collation
  /-- The column collation of the first result column. -/
  columnCollation : Option Collation
  /-- The lowest cell position that the subquery or a subquery inside it reads, if any. -/
  lowest : Option Nat
  /-- Whether SQLite sorts the subquery, a compound, as {lit}`SELECT * FROM (compound)`, so that
  {lit}`IN` and a scalar subquery read the column of that derived table; false for one
  {lit}`SELECT`. -/
  derived : Bool := false
  /-- All columns when this query supplies a FROM source; none for an expression subquery. -/
  source : Option ScopeSource := none
  deriving Repr, DecidableEq

/-- What an expression of the current query may name besides its row: the subqueries after
the query whose expressions resolution resolves, which is {lit}`current` (none for the
statement's query), as {lit}`later`, the shape of subquery {lit}`base + k` at position {lit}`k`;
and the aggregates of the query. Use {lean}`({} : SubqueryShapes)` where neither is modeled. -/
structure SubqueryShapes where
  /-- The index of the subquery whose expressions are resolved, or none for the statement's
  query. -/
  current : Option Nat := none
  /-- The shapes of the subqueries after it, in order. -/
  later : List SubqueryShape := []
  /-- The number of cells of the queries around the current query, which come first in its
  row; 0 for the statement's query. -/
  outer : Nat := 0
  /-- The aggregate calls of the current query as written, which an expression names by index
  ({lit}`Resolved.Expr.aggregateValue`, ADR 0018, D3); empty where no aggregate is modeled. -/
  aggregates : List Syntax.Expr := []
  deriving Repr

/-- The index of the first subquery after the current query. -/
def SubqueryShapes.base (shapes : SubqueryShapes) : Nat :=
  match shapes.current with
  | none => 0
  | some index => index + 1

/-- The shape of the subquery that an expression of the current query names: subquery
{lit}`index` when it comes after the current query and the current query is around it; none
otherwise, which the frontend never gives. -/
def SubqueryShapes.find (shapes : SubqueryShapes) (index : Nat) : Option SubqueryShape :=
  if index < shapes.base then none
  else (shapes.later[index - shapes.base]?).filter (·.parent == shapes.current)

/-- The shape of the subquery whose one result column {lit}`IN` or a scalar subquery reads
({name}`SubqueryShapes.find`): {name}`RestrictionKind.subqueryHere` when resolution has none, and SQLite's {lit}`sub-select returns %d columns - expected 1`
for another number of columns. -/
def SubqueryShapes.column (shapes : SubqueryShapes) (index : Nat) : Except ValueIssue SubqueryShape :=
  match shapes.find index with
  | none => .error (.restriction [] .subqueryHere)
  | some shape =>
    if shape.columns == 1 then .ok shape else .error (.prepare (.subqueryColumns shape.columns))

/-- The smaller of two optional positions. -/
def minPosition : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none | none, some a => some a
  | none, none => none

mutual
/-- The lowest cell position that a resolved expression reads, with the subqueries that it
names ({name}`SubqueryShape.lowest`); none when it reads no cell. -/
def Resolved.Expr.lowestRead (shapes : SubqueryShapes) : Resolved.Expr → Option Nat
  | .column position => some position
  | .literal _ | .now _ | .aggregateValue _ | .parameter _ | .counter _ => none
  | .exists index | .subquery index => (shapes.find index).bind (·.lowest)
  | .inQuery operand index .. => minPosition (operand.lowestRead shapes) ((shapes.find index).bind (·.lowest))
  | .compare _ _ left right _ | .and left right | .or left right | .arithmetic _ left right | .coalesce left right =>
    minPosition (left.lowestRead shapes) (right.lowestRead shapes)
  | .not operand | .isNull operand _ | .cast _ operand => operand.lowestRead shapes
  | .inList operand values .. => minPosition (operand.lowestRead shapes) (Resolved.Arguments.lowestRead shapes values)
  | .json _ arguments | .date _ arguments | .scalar _ arguments => Resolved.Arguments.lowestRead shapes arguments

/-- The lowest cell position that the arguments read ({name}`Resolved.Expr.lowestRead`). -/
def Resolved.Arguments.lowestRead (shapes : SubqueryShapes) : Resolved.Arguments → Option Nat
  | .nil => none
  | .cons head tail => minPosition (head.lowestRead shapes) (Resolved.Arguments.lowestRead shapes tail)
end

/-- Whether the arguments read a cell below {lit}`width`, such as a cell of a query around
the current one ({name}`Resolved.Arguments.lowestRead`). -/
def Resolved.Arguments.readsUnder (shapes : SubqueryShapes) (width : Nat) (arguments : Resolved.Arguments) : Bool :=
  (arguments.lowestRead shapes).any (· < width)

/-- Whether the expression reads a cell below {lit}`width` ({name}`Resolved.Expr.lowestRead`). -/
def Resolved.Expr.readsUnder (shapes : SubqueryShapes) (width : Nat) (expression : Resolved.Expr) : Bool :=
  (expression.lowestRead shapes).any (· < width)

/-- The collation of {lit}`operand IN (q)` ({lit}`sqlite3BinaryCompareCollSeq` of the operand
and the result column of {lit}`q`): the explicit collation of the operand, else of the result
column, else the column collation of the operand, else of the result column, else
{lit}`BINARY`. -/
def inCollation (scope : Scope) (operand : Syntax.Expr) (shape : SubqueryShape) : Collation :=
  (operand.explicitCollation <|> shape.explicitCollation <|> operand.columnCollation scope <|>
    shape.columnCollation).getD .binary

/-! Declared-type origins of query results. SQLite's {lit}`columnType` follows a
column or scalar subquery to its original result expression. For a compound,
this origin follows the right-most term. It differs from the normalized type
of the compound's own source column, which starts from its left-most term. -/

/-- The declared type of the column that a name reads. A merged full-join name
reads a coalesce and has no origin type. Unresolved names and trigger cells also
have none, as SQLite's column-type lookup does not follow trigger expressions. -/
def Scope.nameOriginType (scope : Scope) : NameResolution → Option String
  | .found _ [position] =>
    if scope.triggerCell position then none else scope.originTypeAt position
  | .found _ _ | .missing | .ambiguous => none

/-- The declared-type origin of an expression, as SQLite's {lit}`columnType`
finds it. A column retains its declaration and a scalar subquery retains its
first result's origin. Other expressions, including CAST, COLLATE and unary
plus, have no declaration to retain. -/
def Syntax.Expr.originType (scope : Scope) (shapes : SubqueryShapes) : Syntax.Expr → Option String
  | .identifier name _ => scope.nameOriginType (scope.resolveName name)
  | .qualified source column schema => scope.nameOriginType (scope.resolveSchemaQualified source column schema)
  | .subquery index => (shapes.find index).bind (·.originType)
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. => none

/-- The cell selected by a star-expanded result. RIGHT JOIN can select the later
column; FULL JOIN can produce a coalesce, which has no single source cell. -/
def Scope.starColumnIndex (scope : Scope) (position : Nat) (column : CatalogColumn) : Option Nat :=
  match scope.starOperand position column with
  | .ok (.column index, _) => some index
  | .ok (.literal _, _) | .ok (.compare .., _) | .ok (.and .., _) | .ok (.or .., _)
  | .ok (.not _, _) | .ok (.isNull .., _) | .ok (.arithmetic .., _) | .ok (.cast .., _)
  | .ok (.coalesce .., _) | .ok (.json .., _) | .ok (.now _, _) | .ok (.parameter _, _)
  | .ok (.counter _, _) | .ok (.date .., _) | .ok (.scalar .., _) | .ok (.exists _, _)
  | .ok (.inQuery .., _) | .ok (.subquery _, _) | .ok (.inList .., _)
  | .ok (.aggregateValue _, _) | .error _ => none

/-- The origin of a star-expanded result. A merged FULL JOIN result has no
origin; a selected column follows its query source's original declaration. -/
def Scope.starOriginType (scope : Scope) (position : Nat) (column : CatalogColumn) : Option String :=
  (scope.starColumnIndex position column).bind scope.originTypeAt

/-- The origin type of each result column, including the columns expanded by
stars. Use this list's first element for a scalar subquery's origin. -/
def resultOriginTypes (scope : Scope) (shapes : SubqueryShapes)
    (results : List Syntax.ResultColumn) : List (Option String) :=
  results.flatMap fun
    | .star => scope.visible.map fun (position, column) => scope.starOriginType position column
    | .sourceStar name => ((scope.starColumns? name).getD []).map fun (position, column) =>
      scope.starOriginType position column
    | .expression value _ _ => [value.originType scope shapes]

/-! Normalized column declarations for query sources. SQLite retains a column's
written declaration only when its affinity matches. FLEXNUM uses the spelling
{lit}`NUM` even when an underlying declaration has ordinary NUMERIC affinity. -/

/-- SQLite's normalized declaration for the effective expression affinity.
No affinity has no declaration; a numeric expression uses {lit}`NUM`. -/
def normalizedTypeName : Option Affinity → Option String
  | none => none
  | some .blob => some "BLOB"
  | some .text => some "TEXT"
  | some .integer => some "INT"
  | some .real => some "REAL"
  | some .numeric => some "NUM"

/-- The declaration of a query-source column. Retain the expression's origin
when its affinity matches; otherwise use SQLite's normalized spelling. A
FLEXNUM expression always uses {lit}`NUM`. -/
def queryColumnType (affinity : Option Affinity) (flexibleNumeric : Bool)
    (origin : Option String) : Option String :=
  if flexibleNumeric then some "NUM"
  else if origin.any (fun value => affinity == some (affinityOf (some value))) then origin
  else normalizedTypeName affinity

/-- Whether a name selects a single cell with FLEXNUM metadata. A merged
coalesce, missing name or ambiguous name has no such affinity. -/
def Scope.nameFlexibleNumeric (scope : Scope) : NameResolution → Bool
  | .found _ [position] => !scope.triggerCell position && scope.flexibleNumericAt position
  | .found _ _ | .missing | .ambiguous => false

/-- FLEXNUM metadata inherited from a column or scalar query. COLLATE keeps
the operand's affinity. CAST and unary plus do not inherit this flag. -/
def Syntax.Expr.flexibleNumeric (scope : Scope) (shapes : SubqueryShapes) : Syntax.Expr → Bool
  | .identifier name _ => scope.nameFlexibleNumeric (scope.resolveName name)
  | .qualified source column schema => scope.nameFlexibleNumeric (scope.resolveSchemaQualified source column schema)
  | .subquery index => (shapes.find index).any (·.flexibleNumeric)
  | .collate operand _ => operand.flexibleNumeric scope shapes
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .exists _ | .inQuery .. | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. => false

/-- Whether a result expression is a CAST at its root, which can give a
compound column FLEXNUM metadata. Wrapping the CAST in COLLATE changes this. -/
def Syntax.Expr.isRootCast : Syntax.Expr → Bool
  | .cast .. => true
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .collate .. | .exists _ | .inQuery .. | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. | .identifier .. | .qualified .. | .subquery _ => false

/-- FLEXNUM metadata of each output column, including star expansion. Use the
first flag for a scalar query; a result without columns supplies no flags. -/
def resultFlexibleNumerics (scope : Scope) (shapes : SubqueryShapes)
    (results : List Syntax.ResultColumn) : List Bool :=
  results.flatMap fun
    | .star => scope.visible.map fun (position, column) =>
      (scope.starColumnIndex position column).any scope.flexibleNumericAt
    | .sourceStar name => ((scope.starColumns? name).getD []).map fun (position, column) =>
      (scope.starColumnIndex position column).any scope.flexibleNumericAt
    | .expression value _ _ => [value.flexibleNumeric scope shapes]

/-! The names of the result columns of a compound {lit}`SELECT` that SQLite sorts as
{lit}`SELECT * FROM (compound)` (ADR 0019, D3; {lit}`convertCompoundSelectToSubquery`). The
columns then have the names of the derived table's columns ({lit}`sqlite3ColumnsFromExprList`),
not the names of the left-most term. For example, the column of
{lit}`SELECT a COLLATE NOCASE FROM t EXCEPT SELECT a FROM u ORDER BY 1 COLLATE BINARY` is named
{lit}`a`, and that of the same compound without {lit}`COLLATE BINARY` is named
{lit}`a COLLATE NOCASE`. -/

/-- The name that SQLite gives a result column without {lit}`AS` of a derived table before it
resolves the names ({lit}`sqlite3ColumnsFromExprList`): under its {lit}`COLLATE` operators, the
name of an identifier as written, or the column name of {lit}`x.c` as written; none for any other
expression, whose name is its text. For example,
{lean}`(Syntax.Expr.collate (.identifier (name! "A") .none) (name! "nocase")).writtenName = some "A"`. -/
def Syntax.Expr.writtenName : Syntax.Expr → Option String
  | .collate operand _ => operand.writtenName
  | .identifier name _ => some name.text
  | .qualified _ column _ => some column.text
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => none

/-- The name without a suffix of {lit}`:` and digits, which SQLite removes before it adds a new
suffix: from the end, SQLite skips the digits, but not the first character, and removes the
rest when it stops at {lit}`:`. For example, {assert}`nameStem "a:12" = "a"`,
{assert}`nameStem "a:" = "a"` and {assert}`nameStem "a1" = "a1"`. -/
def nameStem (name : String) : String :=
  let characters := name.toList
  let digits := min (characters.reverse.takeWhile Char.isDigit).length (characters.length - 1)
  let stop := characters.length - 1 - digits
  if characters[stop]? == some ':' then String.ofList (characters.take stop) else name

/-- The first of the {lit}`attempts` candidates that is not in {lit}`taken`, without ASCII
letter case: {lit}`candidate` itself, else its stem ({name}`nameStem`) with the suffix
{lit}`:` and the number of the next attempt, which is {lit}`5 - attempts` with the five
attempts of {lit}`uniqueColumnName`; none when no attempt is left. -/
def uniqueColumnNameAttempt (taken : List String) : Nat → String → Option String
  | 0, _ => none
  | attempts + 1, candidate =>
    if !taken.any (normalizeIdentifier · == normalizeIdentifier candidate) then some candidate
    else uniqueColumnNameAttempt taken attempts s!"{nameStem candidate}:{5 - attempts}"

/-- The name of a column that is unique among the names {lit}`taken`, which SQLite compares
without ASCII letter case: the name itself, else its stem ({name}`nameStem`) with {lit}`:1`,
then with {lit}`:2`, {lit}`:3` and {lit}`:4` ({name}`uniqueColumnNameAttempt`); none when
these names are taken too, as SQLite then adds a random number. -/
def uniqueColumnName (taken : List String) (name : String) : Option String :=
  uniqueColumnNameAttempt taken 5 name

/-- The names of the derived table's columns from the outputs of the left-most term of a
compound: {lit}`names` are the names of the term, the {lit}`AS` alias or the column name of
{lit}`*` and {lit}`x.*`, which stay; an expression without alias has its name as written
({name}`Syntax.Expr.writtenName`), else its text; the names {lit}`true` and {lit}`false` in
any letter case become {lit}`column` with the column number; and each name is made unique
({name}`uniqueColumnName`). None when SQLite would add a random number. -/
def derivedNames (scope : Scope) (results : List Syntax.ResultColumn) (names : List String) : Option (List String) :=
  let written : List (Option String) := results.flatMap fun
    | .star => scope.visible.map fun _ => none
    | .sourceStar source => ((scope.starColumns? source).map (·.map fun _ => none)).getD []
    | .expression value alias text => [some ((alias.map (·.text)).getD (value.writtenName.getD text.text))]
  let plain := (written.zip names).zipIdx.map fun ((given, name), index) =>
    let named := given.getD name
    if normalizeIdentifier named == "true" || normalizeIdentifier named == "false" then s!"column{index + 1}" else named
  plain.foldl (fun taken name => taken.bind fun earlier => (uniqueColumnName earlier name).map (earlier ++ [·])) (some [])

/-! Expression affinity and possible storage classes used to derive source
column metadata. These follow SQLite's expression rules before evaluation. -/

/-- SQLite's numeric and text possibility bits for a result expression. Blob and NULL
possibilities cannot change compound-column affinity and need no bit here. -/
abbrev ExpressionTypes := Bool × Bool

/-- Combine the numeric and text possibilities of two expressions. -/
def ExpressionTypes.union (left right : ExpressionTypes) : ExpressionTypes :=
  (left.1 || right.1, left.2 || right.2)

/-- Possibilities for a column, scalar subquery or CAST from its affinity. -/
def affinityTypes (affinity : Option Affinity) : ExpressionTypes :=
  if affinity.any numericAffinity then (true, false)
  else if affinity == some .text then (false, true) else (true, true)

/-- The affinity of a successfully resolved expression. Only a column, CAST, scalar subquery,
or COLLATE around one has affinity; unary plus removes it. Unknown names have none. -/
def Syntax.Expr.sourceAffinity (scope : Scope) (shapes : SubqueryShapes) : Syntax.Expr → Option Affinity
  | .identifier name _ => match scope.resolveName name with
    | .found _ reads => (scope.nameOperand reads).2
    | .missing | .ambiguous => none
  | .qualified source column schema => match scope.resolveSchemaQualified source column schema with
    | .found _ reads => (scope.nameOperand reads).2
    | .missing | .ambiguous => none
  | .cast _ typeName => some (affinityOf (some typeName))
  | .collate operand _ => operand.sourceAffinity scope shapes
  | .subquery index => (shapes.find index).bind (·.affinity)
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .exists _ | .inQuery .. | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => none

mutual
/-- SQLite's numeric and text possibility bits ({lit}`sqlite3ExprDataType`) after names
resolve. CASE combines its result arms; unary plus retains type possibilities while removing
affinity. A missing double-quoted identifier has become a string, and TRUE/FALSE a number. -/
def Syntax.Expr.sourceTypes (scope : Scope) (shapes : SubqueryShapes) : Syntax.Expr → ExpressionTypes
  | .null | .blob _ => (false, false)
  | .string _ | .concatenate .. => (false, true)
  | .collate operand _ | .positive operand => operand.sourceTypes scope shapes
  | .parameter _ | .call .. | .callStar _ | .currentTime _ => (true, true)
  | value@(.identifier name quote) =>
    match scope.resolveName name with
    | .found .. => affinityTypes (value.sourceAffinity scope shapes)
    | .missing | .ambiguous => if quote == .double then (false, true) else (true, false)
  | value@(.qualified source column schema) =>
    match scope.resolveSchemaQualified source column schema with
    | .found _ reads => if reads.any scope.triggerCell then (true, false)
      else affinityTypes (value.sourceAffinity scope shapes)
    | .missing | .ambiguous => (true, true)
  | value@(.subquery _) | value@(.cast ..) => affinityTypes (value.sourceAffinity scope shapes)
  | .caseOf operands hasBase =>
    let types := Syntax.Expr.sourceTypesList scope shapes operands
    let arms := if hasBase then types.drop 1 else types
    arms.zipIdx.foldl (fun types (arm, index) =>
      if index % 2 == 1 || index + 1 == arms.length then
        ExpressionTypes.union types arm else types) (false, false)
  | .numeric _ | .negate _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .exists _ | .inQuery .. | .inList .. | .between .. | .raise .. => (true, false)

/-- Type possibilities of each expression, used for the result arms of CASE. -/
def Syntax.Expr.sourceTypesList (scope : Scope) (shapes : SubqueryShapes) : List Syntax.Expr → List ExpressionTypes
  | [] => []
  | first :: rest => first.sourceTypes scope shapes :: Syntax.Expr.sourceTypesList scope shapes rest
end

/-! Column metadata for query sources (ADR 0019, D5). SQLite's
{lit}`sqlite3SubqueryColumnTypes` uses every result expression, not only the first column
metadata that scalar and IN subqueries need. Affinity belongs to the expression; a literal
has no affinity, which differs from a catalog column declared without a type. -/

/-- One result column used as a query-source column: name, expression affinity, collation,
type possibilities, and declared-type metadata. Use no affinity for a literal,
BINARY without COLLATE, and omit origin metadata for a result with no declared column. -/
structure DerivedColumn where
  /-- The unique derived-table column name. -/
  name : String
  /-- The expression affinity, including none for a literal. -/
  affinity : Option Affinity
  /-- The expression's collation, BINARY when it has none. -/
  collation : Collation
  /-- The numeric and text possibility bits used to combine compound terms. -/
  types : ExpressionTypes
  /-- The declaration behind this output expression, used when another query
  reads it. A compound follows its right-most term. Omit it for a literal. -/
  originType : Option String := none
  /-- Whether the affinity has SQLite's FLEXNUM metadata. False for ordinary
  expressions; it forces the normalized declaration to {lit}`NUM`. -/
  flexibleNumeric : Bool := false
  /-- Whether the written expression is a CAST at its root. False for a star
  column; a compound uses its first term's flag to select FLEXNUM. -/
  castResult : Bool := false
  /-- The normalized declaration of this source column. Its default follows
  the affinity and origin; a compound recomputes it from its first term. -/
  declaredType : Option String := queryColumnType affinity flexibleNumeric originType
  deriving Repr, DecidableEq

/-- The metadata of successfully resolved result columns, with their original output names.
A merged star column uses the same operand affinity as a written name. -/
def resultSourceColumns (scope : Scope) (shapes : SubqueryShapes) (results : List Syntax.ResultColumn)
    (names : List String) : List DerivedColumn :=
  let starColumn := fun position column =>
    let affinity := match scope.starOperand position column with
      | .ok operand => operand.2
      | .error _ => none
    ({ name := "", affinity, collation := (scope.starCollation position column).getD .binary,
       types := affinityTypes affinity, originType := scope.starOriginType position column,
       flexibleNumeric := (scope.starColumnIndex position column).any scope.flexibleNumericAt } : DerivedColumn)
  let metadata := results.flatMap fun
    | .star => scope.visible.map fun (position, column) => starColumn position column
    | .sourceStar source => ((scope.starColumns? source).getD []).map fun (position, column) =>
      starColumn position column
    | .expression value _ _ =>
      [{ name := "", affinity := value.sourceAffinity scope shapes, collation := value.collationIn scope,
         types := value.sourceTypes scope shapes, originType := value.originType scope shapes,
         flexibleNumeric := value.flexibleNumeric scope shapes, castResult := value.isRootCast }]
  (names.zip metadata).map fun (name, column) => { column with name }

/-- Unique names for the columns of a query source. None means SQLite would choose a random
suffix for a duplicate, outside the deterministic name rules of {name}`derivedNames`. -/
def nameSourceColumns (scope : Scope) (results : List Syntax.ResultColumn)
    (columns : List DerivedColumn) : Option (List DerivedColumn) := do
  let names ← derivedNames scope results (columns.map (·.name))
  pure ((columns.zip names).map fun (column, name) => { column with name })

/-- The affinity of one compound-source column. SQLite takes the first expression with an
affinity, then changes TEXT to BLOB if another term may be numeric, or numeric affinity to
BLOB if another term may be text. No expression with affinity gives none. -/
def compoundSourceAffinity (columns : List DerivedColumn) : Option Affinity :=
  let selected := columns.findIdx? (·.affinity.isSome)
  selected.bind fun index => do
    let affinity ← columns[index]?.bind (·.affinity)
    let others := (columns.take index ++ columns.drop (index + 1)).foldl
      (fun types column => ExpressionTypes.union types column.types) (false, false)
    pure (if affinity == .text && others.1 || numericAffinity affinity && others.2 then .blob else affinity)

/-- Combine all output columns of compound terms. Names, collations and type possibilities
come from the left-most term; affinity follows {name}`compoundSourceAffinity` for each column.
An enclosing expression follows the right-most declared-type origin. The source
column's own declaration instead uses the left-most origin and effective affinity.
A retained numeric affinity from a first-term CAST is FLEXNUM for a compound. -/
def compoundSourceColumns (terms : List (List DerivedColumn)) : List DerivedColumn :=
  ((terms.head?).getD []).mapIdx fun index first =>
    let columns := terms.filterMap (·[index]?)
    let affinity := compoundSourceAffinity columns
    let flexibleNumeric := affinity.any numericAffinity &&
      (columns.find? (·.affinity.isSome)).any (·.flexibleNumeric) ||
      affinity.any numericAffinity && first.castResult && columns.length > 1
    { first with
      affinity := affinity, flexibleNumeric := flexibleNumeric,
      originType := columns.getLast?.bind (·.originType),
      declaredType := queryColumnType affinity flexibleNumeric first.originType }

/-- The scope metadata of an indexed query source. An omitted alias gives unqualified
columns only; a source never has an implicit rowid. Normalized declarations,
expression origins, affinities and FLEXNUM flags each retain their own meaning. -/
def derivedScopeSource (index : Nat) (alias : Option Identifier) (columns : List DerivedColumn) : ScopeSource :=
  { name := alias.getD (name! ""), qualified := alias.isSome, queryIndex := some index, hasRowid := false,
    role := .derivedTable,
    columns := columns.map fun column =>
      { name := Identifier.ofString column.name, declaredType := column.declaredType, collation := column.collation },
    affinities := some (columns.map (·.affinity)),
    originTypes := some (columns.map (·.originType)), flexibleNumeric := columns.map (·.flexibleNumeric) }

end Belay.Sqlite.Model
