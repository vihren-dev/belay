module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.Functions
import Belay.Sqlite.Model.Resolution.Select.JoinUsing

public section

set_option doc.verso true

/-! The collation of an expression as SQLite decides it at prepare time (ADR 0014, D3;
{lit}`sqlite3ExprCollSeq` and {lit}`sqlite3BinaryCompareCollSeq` in 3.51.0). An explicit
{lit}`COLLATE` anywhere in an expression gives its collation; else a column reference, also
under unary plus and {lit}`CAST`, gives its column's collation; else the expression has
none, which compares as {lit}`BINARY`. -/

namespace Belay.Sqlite.Model

mutual
/-- The collation of the first {lit}`COLLATE` in an expression, searched in SQLite's order:
the expression itself, then the left operand, then the right operand or the arguments.
A name that names no collation reads as {lit}`BINARY`; resolution restricts or refuses it
before. -/
def Syntax.Expr.explicitCollation : Syntax.Expr → Option Collation
  | .collate _ name => some ((Collation.named? name).getD .binary)
  | .positive operand | .negate operand | .cast operand _ | .not operand | .isNull operand _
  | .inQuery operand .. =>
    operand.explicitCollation
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.explicitCollation <|> right.explicitCollation
  | .call _ arguments => Syntax.Expr.firstExplicitCollation arguments
  | .inList operand values _ => operand.explicitCollation <|> Syntax.Expr.firstExplicitCollation values
  | .between operand low high _ => operand.explicitCollation <|> low.explicitCollation <|> high.explicitCollation
  | .caseOf operands _ => Syntax.Expr.firstExplicitCollation operands
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .callStar _
  | .exists _ | .subquery _ | .raise .. =>
    none

/-- The first explicit collation of the arguments ({name}`Syntax.Expr.explicitCollation`). -/
def Syntax.Expr.firstExplicitCollation : List Syntax.Expr → Option Collation
  | [] => none
  | argument :: rest => argument.explicitCollation <|> Syntax.Expr.firstExplicitCollation rest
end

/-- The collation of a column reference over the scope, also under unary plus and CAST.
A name that reads one column has that column's collation, including the right column after
a RIGHT JOIN. A coalesce of columns after a FULL JOIN has none, as does any other expression. -/
def Syntax.Expr.columnCollation (scope : Scope) : Syntax.Expr → Option Collation
  | .identifier name _ => match scope.resolveName name with
    | .found _ [position] => scope.columns[position]?.map (·.collation)
    | .found _ _ | .missing | .ambiguous => none
  | .qualified source column schema => match scope.resolveSchemaQualified source column schema with
    | .found _ [position] => scope.columns[position]?.map (·.collation)
    | .found _ _ | .missing | .ambiguous => none
  | .positive operand | .cast operand _ | .collate operand _ => operand.columnCollation scope
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .compare .. | .and .. | .or ..
  | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .exists _ | .inQuery .. | .subquery _
  | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => none

/-- Whether an expression is a column under one {lit}`COLLATE`: a qualified name, or an
unqualified name that reads a column of the scope. The model admits such a
{lit}`GROUP BY` term; a name that reads no column could name a result column. It does not
recurse, so the kernel reduces it in the proofs of conformance cases; a second
{lit}`COLLATE` stays a restriction. -/
def Syntax.Expr.collatedColumn (scope : Scope) : Syntax.Expr → Bool
  | .collate (.identifier name _) _ => (scope.resolveName name matches .found ..)
  | .collate (.qualified ..) _ => true
  | .collate (.collate ..) _ | .collate .null _ | .collate (.numeric _) _ | .collate (.string _) _
  | .collate (.blob _) _ | .collate (.parameter _) _ | .collate (.currentTime _) _ | .collate (.negate _) _ | .collate (.positive _) _
  | .collate (.compare ..) _ | .collate (.and ..) _ | .collate (.or ..) _ | .collate (.not _) _
  | .collate (.isNull ..) _ | .collate (.callStar _) _ | .collate (.call ..) _ | .collate (.arithmetic ..) _
  | .collate (.cast ..) _ | .collate (.exists _) _ | .collate (.inQuery ..) _ | .collate (.subquery _) _
  | .collate (.inList ..) _ | .collate (.between ..) _ | .collate (.caseOf ..) _ | .collate (.concatenate ..) _
  | .collate (.raise ..) _ | .raise .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate ..
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .negate _
  | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. => false

/-- The collation of an expression ({lit}`sqlite3ExprCollSeq`): its explicit collation, else
its column's, else {lit}`BINARY`. It is the collation of an {lit}`ORDER BY` or
{lit}`GROUP BY` term and of the operand of {lit}`min` and {lit}`max`. -/
def Syntax.Expr.collationIn (scope : Scope) (expression : Syntax.Expr) : Collation :=
  (expression.explicitCollation <|> expression.columnCollation scope).getD .binary

/-- The collation of a comparison ({lit}`sqlite3BinaryCompareCollSeq`): the explicit
collation of the left operand, else of the right operand, else the column collation of the
left operand, else of the right, else {lit}`BINARY`. -/
def comparisonCollation (scope : Scope) (left right : Syntax.Expr) : Collation :=
  (left.explicitCollation <|> right.explicitCollation <|> left.columnCollation scope <|>
    right.columnCollation scope).getD .binary

/-- The collation of the expression that a star expands to. A right join can select a
later column; a full join can produce a coalesce with no column collation. This reads the
same expansion as {name}`Scope.starOperand`. -/
def Scope.starCollation (scope : Scope) (position : Nat) (column : CatalogColumn) : Option Collation :=
  match scope.starOperand position column with
  | .ok (.column index, _) => scope.columns[index]?.map (·.collation)
  | .ok _ | .error _ => none

/-- The collation of each result column of a {lit}`SELECT`, in the order of its outputs: a
column of {lit}`*` or {lit}`x.*` has its expanded operand's collation (BINARY when it has none), and an expression its
{name}`Syntax.Expr.collationIn`. An {lit}`ORDER BY` or {lit}`GROUP BY` term that names a
result column has that column's collation. -/
def resultCollations (scope : Scope) (results : List Syntax.ResultColumn) : List Collation :=
  results.flatMap fun
    | .star => scope.visible.map fun (position, column) => (scope.starCollation position column).getD .binary
    | .sourceStar name => ((scope.starColumns? name).map (·.map fun (position, column) => (scope.starCollation position column).getD .binary)).getD []
    | .expression value _ _ => [value.collationIn scope]

/-- An aggregate under the collation of its operand: {lit}`min` and {lit}`max` compare
under it; the other aggregates do not compare values. -/
def Resolved.Aggregate.withCollation (collation : Collation) : Resolved.Aggregate → Resolved.Aggregate
  | .min operand _ => .min operand collation
  | .max operand _ => .max operand collation
  | aggregate@.countRows | aggregate@(.count _) | aggregate@(.sum _) | aggregate@(.avg _)
  | aggregate@(.jsonGroupArray ..) | aggregate@(.jsonGroupObject ..) | aggregate@(.groupConcat ..)
  | aggregate@(.total _) => aggregate

/-! Forms that query expression resolution decides before it resolves an operand: which
calls are aggregates and the issues of calls the model does not evaluate, SQLite's truth
test {lit}`x IS TRUE`, and conditions. -/

/-- The issue of an aggregate where only a row value can be: SQLite's
{lit}`misuse of aggregate function` when {lit}`misuse` is true (in {lit}`WHERE`, or
inside another aggregate), else a model restriction (inside an expression of a
result column). -/
def aggregateIssue (misuse : Bool) (function : String) : ValueIssue :=
  if misuse then .prepare (.misuseOfAggregate function)
  else .restriction [] .aggregateInExpression

/-- The aggregate of one operand that a function name names, after ASCII folding:
{lit}`count`, {lit}`min`, {lit}`max`, {lit}`sum`, {lit}`avg`, {lit}`json_group_array`,
{lit}`jsonb_group_array`, {lit}`group_concat` or {lit}`total`. -/
def aggregateNamed (name : String) : Option (Resolved.Expr → Resolved.Aggregate) :=
  match normalizeIdentifier name with
  | "count" => some .count
  | "min" => some .min
  | "max" => some .max
  | "sum" => some .sum
  | "avg" => some .avg
  | "json_group_array" => some (.jsonGroupArray · false)
  | "jsonb_group_array" => some (.jsonGroupArray · true)
  | "group_concat" => some (.groupConcat · none)
  | "total" => some .total
  | _ => none

/-- The aggregate of two operands that a function name names, after ASCII folding:
{lit}`json_group_object`, {lit}`jsonb_group_object`, and {lit}`group_concat` and {lit}`string_agg`
with a separator. -/
def pairAggregateNamed (name : String) : Option (Resolved.Expr → Resolved.Expr → Resolved.Aggregate) :=
  match normalizeIdentifier name with
  | "json_group_object" => some (.jsonGroupObject · · false)
  | "jsonb_group_object" => some (.jsonGroupObject · · true)
  | "group_concat" | "string_agg" => some fun operand separator => .groupConcat operand (some separator)
  | _ => none

/-- Whether an aggregate writes its operand as a JSON value, so that the JSON subtype of the
operand matters: {lit}`json_group_array` and {lit}`json_group_object`. -/
def Resolved.Aggregate.writesJson : Resolved.Aggregate → Bool
  | .jsonGroupArray .. | .jsonGroupObject .. => true
  | .countRows | .count _ | .min .. | .max .. | .sum _ | .avg _ | .groupConcat .. | .total _ => false

/-- Whether a call is an aggregate of the model: {lit}`count(*)` and {lit}`count()`, or a
named aggregate of one operand ({name}`aggregateNamed`) or of two ({name}`pairAggregateNamed`). -/
def aggregateCall : Syntax.Expr → Bool
  | .callStar name | .call name [] => normalizeIdentifier name == "count"
  | .call name [_] => (aggregateNamed name).isSome
  | .call name [_, _] => (pairAggregateNamed name).isSome
  | .call _ (_ :: _ :: _ :: _) => false
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => false

/-- The restriction for a function call that the model does not evaluate. -/
def unmodeledFunction : ValueIssue :=
  .restriction [] .unmodeledFunction

/-- The issue of a call where the model does not evaluate calls, such as a {lit}`GROUP BY`
term: SQLite's {lit}`no such function` for a name that names no function of the catalog
({name}`builtinFunction?`), else {name}`unmodeledFunction`. -/
def callIssue (name : String) : ValueIssue :=
  if (builtinFunction? (normalizeIdentifier name)).isNone then .prepare (.noSuchFunction name) else unmodeledFunction

/-- Whether an expression is an unquoted {lit}`TRUE` or {lit}`FALSE` after looking through
{lit}`COLLATE` clauses. Other operators, including unary plus, end the truth test. -/
def Syntax.Expr.unquotedBoolean : Syntax.Expr → Bool
  | .collate operand _ => operand.unquotedBoolean
  | .identifier name quote => quote == .none && booleanKeywordName name
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .qualified .. | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => false

/-- Whether a comparison is SQLite's truth test: {lit}`IS` or {lit}`IS NOT` whose right
operand, possibly collated, is an unquoted {lit}`TRUE` or {lit}`FALSE` that names no column and resolved to
its keyword value. SQLite then tests the truth of the left operand ({lit}`TK_TRUTH`):
{lit}`2 IS TRUE` is 1, although {lit}`2 IS 1` is 0. Resolution gives the test as
{lit}`(NOT NOT x) IS 1` for TRUE and {lit}`(NOT x) IS 1` for FALSE, with {lit}`IS NOT` for the
negated test. -/
def truthTest (operator : Comparison) (right : Syntax.Expr) (resolved : Resolved.Expr) : Bool :=
  (operator == .is || operator == .isNot) && right.unquotedBoolean && resolved.literal?.isSome

/-- The restriction for a result column alias inside an expression. -/
def aliasInExpression : ValueIssue :=
  .restriction [] .aliasInExpression

/-- A condition: the resolved expression of an operand, whose truth SQLite takes
({lit}`truthy`), with the issue of the operand under {lit}`path`. Every value is a
condition. -/
def condition (path : List Nat) : Except ValueIssue Operand → Except ValueIssue Resolved.Expr
  | .ok (expression, _) => .ok expression
  | .error issue => .error (issue.under path)

/-! The resolution of a function call after its arguments resolved (ADR 0015, D1 and D2), in
the order of SQLite 3.51.0's {lit}`resolveExprStep`: the errors of the arguments come first,
then the name and the number of arguments against the catalog
({name}`Belay.Sqlite.Model.builtinFunction?`),
then an aggregate where only a row value can be, then the function. -/

/-- Whether a numeric literal is a REAL token of SQLite's tokenizer: it has a point or an
exponent and is no hexadecimal integer. -/
def realToken (text : String) : Bool :=
  let bytes := text.toUTF8.toList
  !(bytes.take 2 == [48, 120] || bytes.take 2 == [48, 88]) && bytes.any fun byte => byte == 46 || byte == 101 || byte == 69

/-- Whether the second argument of {lit}`likelihood` is what SQLite accepts
({lit}`exprProbability`): a REAL literal of at most 1.0. A sign, an integer or text is not. -/
def likelihoodConstant : Syntax.Expr → Bool
  | .numeric text => realToken text && (atof text.toUTF8.toList).1 ≤ 1.0
  | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => false

/-- The collation of a call that compares its arguments ({lit}`SQLITE_FUNC_NEEDCOLL`): the
explicit or column collation of the left-most argument that has one, else {lit}`BINARY`. A
column without {lit}`COLLATE` has {lit}`BINARY`, so it decides. -/
def functionCollation (scope : Scope) (arguments : List Syntax.Expr) : Collation :=
  (arguments.findSome? fun argument => argument.explicitCollation <|> argument.columnCollation scope).getD .binary

/-- The first resolved argument, or NULL. -/
def Resolved.Arguments.first : Resolved.Arguments → Resolved.Expr
  | .nil => .literal .null
  | .cons head _ => head

/-- A call of a scalar function of the catalog over its resolved arguments, with no
affinity, as SQLite gives a function result none: {lit}`COALESCE` and {lit}`ifnull` are a
chain of {name}`Resolved.Expr.coalesce`; {lit}`likely`, {lit}`unlikely` and {lit}`likelihood`
are their first argument, and {lit}`likelihood` needs {name}`likelihoodConstant`; a JSON or
date and time function keeps its form; {lit}`changes`, {lit}`total_changes` and
{lit}`last_insert_rowid` are {name}`Resolved.Expr.counter` (ADR 0024, D2); the functions of ADR 0015 are
{name}`Resolved.Expr.scalar`; any other function is {name}`unmodeledFunction`. -/
def scalarCall (scope : Scope) (name : String) (written : List Syntax.Expr) (arguments : Resolved.Arguments) :
    Except ValueIssue Operand :=
  let scalar := fun (function : Resolved.ScalarFunction) => Except.ok (Resolved.Expr.scalar function arguments, none)
  match normalizeIdentifier name with
  | "coalesce" | "ifnull" => .ok (coalesceOf arguments, none)
  | "likely" | "unlikely" => .ok (arguments.first, none)
  | "likelihood" =>
    if (written[1]?.map likelihoodConstant).getD false then .ok (arguments.first, none)
    else .error (.prepare .likelihoodArgument)
  | "changes" => .ok (.counter .changes, none)
  | "total_changes" => .ok (.counter .totalChanges, none)
  | "last_insert_rowid" => .ok (.counter .lastInsertRowid, none)
  | "typeof" => scalar .typeof
  | "length" => scalar .length
  | "octet_length" => scalar .octetLength
  | "abs" => scalar .abs
  | "sign" => scalar .sign
  | "zeroblob" => scalar .zeroblob
  | "iif" | "if" => scalar .iif
  | "nullif" => scalar (.nullif (functionCollation scope written))
  | "min" => scalar (.min (functionCollation scope written))
  | "max" => scalar (.max (functionCollation scope written))
  | "like" => scalar .like
  | "glob" => scalar .glob
  | "lower" => scalar .lower
  | "upper" => scalar .upper
  | "substr" | "substring" => scalar .substr
  | "instr" => scalar .instr
  | "replace" => scalar .replace
  | "trim" => scalar (.trim .both)
  | "ltrim" => scalar (.trim .leading)
  | "rtrim" => scalar (.trim .trailing)
  | "hex" => scalar .hex
  | "unhex" => scalar .unhex
  | "quote" => scalar .quote
  | "unistr_quote" => scalar .unistrQuote
  | "char" => scalar .char
  | "unicode" => scalar .unicode
  | "unistr" => scalar .unistr
  | "concat" => scalar .concat
  | "concat_ws" => scalar .concatWs
  | "round" => scalar .round
  | "floor" => scalar .floor
  | "ceil" | "ceiling" => scalar .ceil
  | "trunc" => scalar .trunc
  | "sqrt" => scalar .sqrt
  | "pi" => scalar .pi
  | "degrees" => scalar .degrees
  | "radians" => scalar .radians
  | "mod" => scalar .mod
  | "printf" | "format" => scalar .printf
  | _ => match jsonFunctionNamed name, dateFunctionNamed name with
    | some function, _ => jsonCall name function arguments
    | none, some function => dateCall function arguments
    | none, none => .error unmodeledFunction

/-- A call over its resolved arguments ({lit}`resolveExprStep` after the arguments): a name
that names no function is {name}`ExprError.noSuchFunction`; a number of arguments that no
form accepts is {name}`ExprError.wrongArgumentCount`, with the name as written; an aggregate
call is {name}`aggregateIssue` for the aggregates of the model and, outside {lit}`misuse`,
{name}`unmodeledFunction` for the others; a window function is {name}`unmodeledFunction`;
else {name}`scalarCall`. For example, {lit}`nosuch(1)` is {lit}`no such function: nosuch`. -/
def callOperand (scope : Scope) (misuse : Bool) (name : String) (written : List Syntax.Expr)
    (arguments : Resolved.Arguments) : Except ValueIssue Operand :=
  match builtinFunction? (normalizeIdentifier name) with
  | none => .error (.prepare (.noSuchFunction name))
  | some function =>
    if !function.accepts written.length then .error (.prepare (.wrongArgumentCount name))
    else if function.isAggregateCall written.length then
      .error (if misuse || (aggregateNamed name).isSome || (pairAggregateNamed name).isSome then aggregateIssue misuse name
        else unmodeledFunction)
    else if function.scalar.isNone then .error unmodeledFunction
    else scalarCall scope name written arguments

/-- The issue of {lit}`name(*)` other than {lit}`count(*)`: {name}`ExprError.noSuchFunction` for
a name that names no function, else {name}`ExprError.wrongArgumentCount`, as SQLite reports. -/
def starCallIssue (name : String) : ValueIssue :=
  match builtinFunction? (normalizeIdentifier name) with
  | none => .prepare (.noSuchFunction name)
  | some _ => .prepare (.wrongArgumentCount name)

end Belay.Sqlite.Model
