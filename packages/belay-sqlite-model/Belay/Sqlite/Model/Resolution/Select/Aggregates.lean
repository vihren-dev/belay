module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.Functions
import Belay.Sqlite.Model.Resolution.Select.Operands

public section

set_option doc.verso true

/-! The terms of a {lit}`SELECT` that name a result column or a number (ADR 0012, slice 1):
integer literals, the result column that an {lit}`ORDER BY` or {lit}`GROUP BY` term names,
the {lit}`LIMIT` and {lit}`OFFSET` values and parameters, and the checks of grouped result columns. -/

namespace Belay.Sqlite.Model

/-- The index of the first result column whose alias has the folded name. -/
def aliasIndex (names : List (Option Identifier)) (name : Identifier) : Option Nat :=
  names.findIdx? fun alias => alias.any (·.sameName name)

mutual
/-- Whether an expression of an aggregate query reads only its grouping terms and its
aggregates (ADR 0018, D3): it is a grouping term, a value that reads no cell, or an expression
of such parts. A column outside the grouping terms, and a subquery, which can read one, are
bare: SQLite reads them from a row of the group that it chooses. -/
def Resolved.Expr.grouped (terms : List Resolved.Expr) (expression : Resolved.Expr) : Bool :=
  terms.contains expression || match expression with
  | .literal _ | .now _ | .aggregateValue _ | .parameter _ | .counter _ => true
  | .column _ | .exists _ | .inQuery .. | .subquery _ => false
  | .compare _ _ left right _ | .and left right | .or left right | .arithmetic _ left right | .coalesce left right =>
    left.grouped terms && right.grouped terms
  | .not operand | .isNull operand _ | .cast _ operand => operand.grouped terms
  | .json _ arguments | .date _ arguments | .scalar _ arguments => Resolved.Arguments.grouped terms arguments
  | .inList operand values .. => operand.grouped terms && Resolved.Arguments.grouped terms values

/-- Whether every argument is grouped ({name}`Resolved.Expr.grouped`). -/
def Resolved.Arguments.grouped (terms : List Resolved.Expr) : Resolved.Arguments → Bool
  | .nil => true
  | .cons head tail => head.grouped terms && Resolved.Arguments.grouped terms tail
end

/-- Whether a result column of an aggregate query is admitted by the model: an
aggregate, or a scalar that reads only the grouping terms and aggregates
({name}`Resolved.Expr.grouped`). SQLite also admits other scalars ("bare columns", whose row
it chooses); that is a model restriction. -/
def groupedOutput (terms : List Resolved.Expr) : Resolved.Output → Bool
  | .aggregate _ => true
  | .scalar expression => expression.grouped terms

/-- The result column that an {lit}`ORDER BY` or {lit}`GROUP BY` term names: an integer
{lit}`k` from 1 to the number of columns names column {lit}`k - 1`; an identifier
names the first column with that alias. {lit}`some (.error ())` is an integer out of
range; {lean}`(none : Option (Except Unit Nat))` is any other term. -/
def namedResult (names : List (Option Identifier)) : Syntax.Expr → Option (Except Unit Nat)
  | .identifier name _ => (aliasIndex names name).map .ok
  | term@.null | term@(.numeric _) | term@(.string _) | term@(.blob _) | term@(.parameter _) | term@(.currentTime _)
  | term@(.negate _) | term@(.positive _) | term@(.compare ..) | term@(.and ..)
  | term@(.or ..) | term@(.not _) | term@(.isNull ..) | term@(.callStar _) | term@(.call ..)
  | term@(.arithmetic ..) | term@(.cast ..) | term@(.qualified ..) | term@(.collate ..) | term@(.exists _)
  | term@(.inQuery ..) | term@(.subquery _) | term@(.inList ..) | term@(.between ..) | term@(.caseOf ..)
  | term@(.concatenate ..) | term@(.raise ..) =>
    (integerLiteral term).map fun (number : Int) =>
      if 1 ≤ number ∧ number ≤ (names.length : Int) then .ok (number.toNat - 1) else .error ()

/-- The column number of an {lit}`ORDER BY` or {lit}`GROUP BY` term ({lit}`sqlite3ExprIsInteger`): an
integer literal from 0 to 2147483647, also in hexadecimal, under unary plus and minus, which
negates it; none for any other expression, such as {lit}`2147483648` or {lit}`1.0`. For example
{lean}`columnNumber (.negate (.numeric "1")) = some (-1)`. -/
def columnNumber : Syntax.Expr → Option Int
  | .numeric text => match numericValue text false with
    | .integer value => if 0 ≤ value ∧ value ≤ 2147483647 then some value else none
    | .real | .hexTooBig => none
  | .positive operand => columnNumber operand
  | .negate operand => (columnNumber operand).map (- ·)
  | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .compare .. | .and .. | .or ..
  | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast .. | .qualified .. | .collate ..
  | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => none

/-- The expression without the {lit}`COLLATE` operators around it
({lit}`sqlite3ExprSkipCollate`), and whether each of their names names a collation. -/
def Syntax.Expr.withoutCollate : Syntax.Expr → Syntax.Expr × Bool
  | .collate operand name =>
    let (inner, known) := operand.withoutCollate
    (inner, known && (Collation.named? name).isSome)
  | expression@.null | expression@(.numeric _) | expression@(.string _) | expression@(.blob _)
  | expression@(.parameter _) | expression@(.currentTime _) | expression@(.identifier ..) | expression@(.negate _)
  | expression@(.positive _) | expression@(.compare ..) | expression@(.and ..) | expression@(.or ..)
  | expression@(.not _) | expression@(.isNull ..) | expression@(.callStar _) | expression@(.call ..)
  | expression@(.arithmetic ..) | expression@(.cast ..) | expression@(.qualified ..) | expression@(.exists _)
  | expression@(.inQuery ..) | expression@(.subquery _) | expression@(.inList ..) | expression@(.between ..)
  | expression@(.caseOf ..) | expression@(.concatenate ..) | expression@(.raise ..) => (expression, true)


/-- The number of a lone parameter; {lean}`(none : Option Nat)` for any other expression, also
for an expression that holds a parameter. -/
def Syntax.Expr.parameterNumber? : Syntax.Expr → Option Nat
  | .parameter number => some number
  | .null | .numeric _ | .string _ | .blob _ | .currentTime _ | .identifier .. | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. => none

/-- Resolve a {lit}`LIMIT` or {lit}`OFFSET` expression to its integer literal and the number of
its parameter: {lit}`(some value, none)` for an integer literal, {lit}`(none, some number)` for
a lone parameter, whose value is read when the query runs, and {lit}`(none, none)` without the
clause. Every other expression is the {lit}`windowValue` restriction. -/
def windowValue (path : List Nat) : Option Syntax.Expr → Except ValueIssue (Option Int × Option Nat)
  | none => .ok (none, none)
  | some term => match integerLiteral term, term.parameterNumber? with
    | some value, _ => .ok (some value, none)
    | none, some number => .ok (none, some number)
    | none, none => .error (.restriction path .windowValue)

/-- Whether a query is a model restriction because SQLite may skip a failing group: it
has {lit}`GROUP BY`, a {lit}`LIMIT` or {lit}`OFFSET`, and a result column that can fail
({name}`Resolved.Output.canFail`). SQLite finalizes the groups in an order that the
model does not describe and stops at the window, so it may never compute a group
whose {lit}`SUM` overflows. -/
def windowSkipsFailure (groupBy : List Syntax.Expr) (limit offset : Option Syntax.Expr)
    (outputs : List Resolved.Output) : Bool :=
  !groupBy.isEmpty && (limit.isSome || offset.isSome) && outputs.any Resolved.Output.canFail

/-! The aggregates of a query (ADR 0018, D3): the aggregate calls of its result columns,
{lit}`HAVING` and {lit}`ORDER BY`, which resolution lists so that an expression names one by its
index ({lit}`Resolved.Expr.aggregateValue`), and the resolution of one aggregate call. -/

mutual
/-- The aggregate calls of an expression as written ({name}`aggregateCall`), in written order,
without the calls inside their arguments, which are SQLite's {lit}`misuse of aggregate function`.
A subquery's expressions are not parts of the expression that names it. -/
def Syntax.Expr.aggregateCalls (expression : Syntax.Expr) : List Syntax.Expr :=
  if aggregateCall expression then [expression] else match expression with
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.aggregateCalls ++ right.aggregateCalls
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _ | .collate operand _
  | .inQuery operand .. => operand.aggregateCalls
  | .call _ arguments | .caseOf arguments _ => Syntax.Expr.aggregateCallsIn arguments
  | .inList operand values _ => operand.aggregateCalls ++ Syntax.Expr.aggregateCallsIn values
  | .between operand low high _ => operand.aggregateCalls ++ low.aggregateCalls ++ high.aggregateCalls
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified ..
  | .callStar _ | .exists _ | .subquery _ | .raise .. => []

/-- The aggregate calls of each expression in order ({name}`Syntax.Expr.aggregateCalls`). -/
def Syntax.Expr.aggregateCallsIn : List Syntax.Expr → List Syntax.Expr
  | [] => []
  | expression :: rest => expression.aggregateCalls ++ Syntax.Expr.aggregateCallsIn rest
end

mutual
/-- The path of the first aggregate call that is the same as {lit}`target` in an expression, in the
layout of the paths of {name}`resolveOperandTraced`, in the order of
{name}`Syntax.Expr.aggregateCalls`; none when there is no such call. -/
def Syntax.Expr.callPath? (expression target : Syntax.Expr) : Option (List Nat) :=
  if aggregateCall expression then (if target.same expression then some [] else none) else match expression with
  | .compare _ left right | .arithmetic _ left right =>
    (left.callPath? target).map ([1] ++ ·) <|> (right.callPath? target).map ([2] ++ ·)
  | .and left right | .or left right | .concatenate left right =>
    (left.callPath? target).map ([0] ++ ·) <|> (right.callPath? target).map ([1] ++ ·)
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _ | .collate operand _
  | .inQuery operand .. => (operand.callPath? target).map ([0] ++ ·)
  | .call _ arguments => Syntax.Expr.callPathIn target [1] 0 arguments
  | .caseOf arguments _ => Syntax.Expr.callPathIn target [0] 0 arguments
  | .inList operand values _ =>
    (operand.callPath? target).map ([0] ++ ·) <|> Syntax.Expr.callPathIn target [1] 0 values
  | .between operand low high _ =>
    (operand.callPath? target).map ([0] ++ ·) <|> (low.callPath? target).map ([1] ++ ·)
      <|> (high.callPath? target).map ([2] ++ ·)
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified ..
  | .callStar _ | .exists _ | .subquery _ | .raise .. => none

/-- The path of the first aggregate call that is the same as {lit}`target` in a list of expressions,
as {lit}`prefix_` followed by the position, counted from {lit}`index`. -/
def Syntax.Expr.callPathIn (target : Syntax.Expr) (prefix_ : List Nat) (index : Nat) : List Syntax.Expr → Option (List Nat)
  | [] => none
  | expression :: rest =>
    (expression.callPath? target).map (prefix_ ++ [index] ++ ·) <|> Syntax.Expr.callPathIn target prefix_ (index + 1) rest
end

/-- Resolve one aggregate call ({name}`aggregateCall`): {lit}`count(*)` and {lit}`count()` count the
rows, an aggregate of one or two operands resolves them with aggregates as misuse. An operand
that reads a cell of a query around the current one is {name}`RestrictionKind.outerAggregate`,
and a JSON aggregate over a value whose JSON subtype the model does not describe is
{name}`RestrictionKind.jsonSubtype`. The issue and the occurrences of operand {lit}`k` are at {lit}`[1, k]`. -/
def resolveAggregateCallTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) :
    Syntax.Expr → Traced ValueIssue Resolved.Aggregate
  | .callStar _ | .call _ [] => pure .countRows
  | .call name [operand] => match aggregateNamed name with
    | some aggregate => do
      let (resolved, _) ← (resolveOperandTraced dqs scope shapes true operand).under [1, 0]
      if resolved.readsUnder shapes shapes.outer then throw (.restriction [] .outerAggregate)
      if (aggregate resolved).writesJson && resolved.subtypeUndescribed then throw (.restriction [1, 0] .jsonSubtype)
      pure ((aggregate resolved).withCollation (operand.collationIn scope))
    | none => throw (.restriction [] .aggregateInExpression)
  | .call name [first, second] => match pairAggregateNamed name with
    | some aggregate => do
      let (label, _) ← (resolveOperandTraced dqs scope shapes true first).under [1, 0]
      let (operand, _) ← (resolveOperandTraced dqs scope shapes true second).under [1, 1]
      if (Resolved.Expr.coalesce label operand).readsUnder shapes shapes.outer then
        throw (.restriction [] .outerAggregate)
      if operand.subtypeUndescribed then throw (.restriction [1, 1] .jsonSubtype)
      pure (aggregate label operand)
    | none => throw (.restriction [] .aggregateInExpression)
  | .call _ (_ :: _ :: _ :: _) | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier ..
  | .qualified .. | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. => throw (.restriction [] .aggregateInExpression)

/-- The aggregate that one call stands for: {name}`resolveAggregateCallTraced` without its trace. -/
def resolveAggregateCall (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (call : Syntax.Expr) :
    Except ValueIssue Resolved.Aggregate :=
  (resolveAggregateCallTraced dqs scope shapes call).drop

mutual
/-- Whether an expression as written has a subquery: {lit}`EXISTS`, {lit}`IN (query)` or a scalar
subquery, anywhere in it. -/
def Syntax.Expr.hasSubquery : Syntax.Expr → Bool
  | .exists _ | .inQuery .. | .subquery _ => true
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.hasSubquery || right.hasSubquery
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _ | .collate operand _ =>
    operand.hasSubquery
  | .call _ arguments | .caseOf arguments _ => Syntax.Expr.hasSubqueryIn arguments
  | .inList operand values _ => operand.hasSubquery || Syntax.Expr.hasSubqueryIn values
  | .between operand low high _ => operand.hasSubquery || low.hasSubquery || high.hasSubquery
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified ..
  | .callStar _ | .raise .. => false

/-- Whether some expression has a subquery ({name}`Syntax.Expr.hasSubquery`). -/
def Syntax.Expr.hasSubqueryIn : List Syntax.Expr → Bool
  | [] => false
  | expression :: rest => expression.hasSubquery || Syntax.Expr.hasSubqueryIn rest
end

/-- Resolve {lit}`GROUP BY` term {lit}`item` that is an expression (ADR 0030, D4), in a query whose
result columns have the aliases {lit}`aliases`: an aggregate anywhere in the term is SQLite's
{lit}`aggregate functions are not allowed in the GROUP BY clause`; a subquery is
{name}`RestrictionKind.groupByTerm`; a result alias inside the term is
{name}`RestrictionKind.aliasInExpression`; any other term resolves as a {lit}`WHERE` operand does,
with its collation ({lit}`Syntax.Expr.collationIn`). For example {lit}`GROUP BY lower(a)` resolves
to the call of {lit}`lower` on the column. -/
def resolveGroupExpressionTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (aliases : List (Option Identifier)) (item : Nat) (term : Syntax.Expr) : Traced ValueIssue (Resolved.Expr × Collation) :=
  if !term.aggregateCalls.isEmpty then throw (.prepare .aggregateInGroupBy)
  else if term.hasSubquery then throw (.restriction [4, item] .groupByTerm)
  else if namesAlias scope (aliases.filterMap id) term then throw (aliasInExpression.under [4, item])
  else ((resolveOperandTraced dqs scope shapes true term).under [4, item]).map (·.1, term.collationIn scope)

/-- Resolve {lit}`GROUP BY` term {lit}`item` of a query whose result columns are {lit}`outputs`,
with aliases {lit}`aliases` and collations {lit}`collations` (ADR 0030, D4):
- a name is a column of the scope first and a result alias second; the occurrence of an alias is
  the result column that it names, and a name that is neither lists the aliases among its
  candidates;
- an integer ({name}`columnNumber`) names its result column, and one out of range is SQLite's
  {lit}`GROUP BY term out of range` error;
- the result column that a number or an alias names gives its expression and collation;
- a number or an alias under {lit}`COLLATE` names its result column in the same way, with the
  explicit collation, as SQLite reads the term without {lit}`COLLATE` (ADR 0030, D4 note); an
  unknown collation name there is {name}`RestrictionKind.unknownCollation`, as in any other
  expression;
- every other term is an expression ({name}`resolveGroupExpressionTraced`).

An aggregate, also inside the result column that a number or an alias names, is SQLite's
{lit}`aggregate functions are not allowed in the GROUP BY clause`. A result alias inside a larger
term is {name}`RestrictionKind.aliasInExpression`. A subquery is
{name}`RestrictionKind.groupByTerm`. -/
def resolveGroupTermTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (aliases : List (Option Identifier))
    (outputs : List (Resolved.Output × String × Option Affinity)) (collations : List Collation) (item : Nat)
    (term : Syntax.Expr) : Traced ValueIssue (Resolved.Expr × Collation) :=
  let grouped := fun (column : Nat) => match outputs[column]? with
    | some (.scalar expression, _) =>
      if expression.any (· matches .aggregateValue _) then .error (.prepare .aggregateInGroupBy)
      else .ok (expression, collations.getD column .binary)
    | some (.aggregate _, _) | none => .error (.prepare .aggregateInGroupBy)
  let operand := fun (resolved : Traced ValueIssue Operand) =>
    (resolved.under [4, item]).map (·.1, term.collationIn scope)
  let numbered := fun (number : Int) (collation : Option Collation) =>
    if 1 ≤ number ∧ number ≤ (outputs.length : Int) then
      Traced.lift ((grouped (number.toNat - 1)).map fun (key, own) => (key, collation.getD own))
    else throw (.prepare (.groupByOutOfRange (item + 1) outputs.length))
  match term with
    | .identifier name quote => match scope.resolveName name, aliasIndex aliases name with
      | .missing, some column => do
        Traced.record { aliasUseOccurrence name quote column with path := [4, item] }
        Traced.lift (grouped column)
      | .found .., _ | .missing, none | .ambiguous, _ =>
        operand (identifierTraced dqs scope name quote (aliasCandidates aliases))
    | .collate .. =>
      if term.collatedColumn scope then operand (resolveOperandTraced dqs scope shapes true term)
      else match columnNumber term.withoutCollate.1, term.withoutCollate.1 with
        | some number, _ => do
          unless term.withoutCollate.2 do throw (.restriction [4, item] .unknownCollation)
          numbered number (some (term.collationIn scope))
        | none, .identifier name quote => match scope.resolveName name, aliasIndex aliases name with
          | .missing, some column => do
            unless term.withoutCollate.2 do throw (.restriction [4, item] .unknownCollation)
            Traced.record { aliasUseOccurrence name quote column with path := [4, item] }
            Traced.lift ((grouped column).map fun (key, _) => (key, term.collationIn scope))
          | .found .., _ | .missing, none | .ambiguous, _ => resolveGroupExpressionTraced dqs scope shapes aliases item term
        | none, _ => resolveGroupExpressionTraced dqs scope shapes aliases item term
    | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .qualified .. | .negate _
    | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
    | .cast .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate ..
    | .raise .. => match columnNumber term with
      | some number => numbered number none
      | none => resolveGroupExpressionTraced dqs scope shapes aliases item term

/-- The resolved grouping term {lit}`item`: {name}`resolveGroupTermTraced` without its trace. -/
def resolveGroupTerm (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (aliases : List (Option Identifier))
    (outputs : List (Resolved.Output × String × Option Affinity)) (collations : List Collation) (item : Nat)
    (term : Syntax.Expr) : Except ValueIssue (Resolved.Expr × Collation) :=
  (resolveGroupTermTraced dqs scope shapes aliases outputs collations item term).drop

/-! Resolved shapes of a whole-table count and a single aggregate. -/

namespace Resolved

/-- The count query of the given sources, {lit}`WHERE` condition and result name: an aggregate query of one
group with the one result column {lit}`count(*)`, and without grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` or compound, that reads no cell of an outer query. -/
def Query.countOf (sources : List QuerySource) (filter : Option Expr) (name : String) : Query :=
  { sources, filter, aggregate := true, groupBy := [], columns := [.aggregate .countRows], names := [name],
    orderBy := [], offset := 0, limit := none, limitParameter := none, offsetParameter := none, outer := 0,
    aggregates := [], having := none, distinct := none }

end Resolved

/-- The whole-table aggregate query of the given sources, {lit}`WHERE` condition, aggregate and result name: an aggregate
query of one group with the one result column the aggregate, and without grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` or compound, that reads no cell of an outer query, and whose deciding call is the aggregate when it
is {lit}`min` or {lit}`max` ({name}`Resolved.Aggregate.minOrMax`). For example, {lit}`SELECT sum(c) FROM t` is
the whole-table aggregate query of the table, no condition, the aggregate {lit}`sum` of the column {lit}`c`. -/
def Resolved.Query.aggregateOf (sources : List Resolved.QuerySource) (filter : Option Resolved.Expr)
    (aggregate : Resolved.Aggregate) (name : String) : Resolved.Query :=
  { sources, filter, aggregate := true, groupBy := [], columns := [.aggregate aggregate], names := [name],
    orderBy := [], offset := 0, limit := none, limitParameter := none, offsetParameter := none, outer := 0,
    aggregates := [], having := none, distinct := none, deciding := aggregate.minOrMax }

/-! Where SQLite refuses a function that is not deterministic (ADR 0024, D5). SQLite gives
{lit}`non-deterministic functions prohibited in ...` while it walks the names of a generated
column, an index expression or the filter of a partial index, for {lit}`changes()`,
{lit}`total_changes()`, {lit}`last_insert_rowid()`, {lit}`random()` and {lit}`randomblob(n)`,
as for the time keywords. Which error of the walk SQLite reports depends on the order of the walk:
an error replaces an earlier message, and some errors stop the walk (checked natively, 3.51.0).
So {lit}`count(a) + changes()` gives the non-deterministic error and {lit}`changes() + count(a)` the
misuse, {lit}`nosuch + changes()` gives {lit}`no such column`, and {lit}`abs(nosuch) + changes()`
gives the non-deterministic error. The model gives the error of the call where it is the only
error of the walk, and the restriction {lit}`nondeterministicErrorOrder` for an expression with
such a call and another error. -/

/-- The number of arguments that makes a call of the function a call that SQLite refuses in a
schema position, or none for another function: none for the name {lit}`changes`,
{lit}`total_changes`, {lit}`last_insert_rowid` and {lit}`random`, one for {lit}`randomblob`.
A call with another number of arguments is a prepare error of its own. -/
def nondeterministicArity (name : String) : Option Nat :=
  match normalizeIdentifier name with
  | "changes" | "total_changes" | "last_insert_rowid" | "random" => some 0
  | "randomblob" => some 1
  | _ => none

namespace Syntax

/-- Whether the call is one that SQLite refuses in a schema position
({name}`Belay.Sqlite.Model.nondeterministicArity`), with its number of arguments. -/
def Expr.isNondeterministicCall (name : String) (arguments : List Expr) : Bool :=
  nondeterministicArity name == some arguments.length

mutual
/-- Whether an expression has a call of {name}`Expr.isNondeterministicCall` anywhere in it. -/
def Expr.hasNondeterministicCall : Expr → Bool
  | .call name arguments => Expr.isNondeterministicCall name arguments || Expr.anyNondeterministicCall arguments
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.hasNondeterministicCall || right.hasNondeterministicCall
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ | .inQuery operand .. => operand.hasNondeterministicCall
  | .caseOf arguments _ => Expr.anyNondeterministicCall arguments
  | .inList operand values _ => operand.hasNondeterministicCall || Expr.anyNondeterministicCall values
  | .between operand low high _ =>
    operand.hasNondeterministicCall || low.hasNondeterministicCall || high.hasNondeterministicCall
  | .raise _ (some message) => message.hasNondeterministicCall
  | .raise _ none | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier ..
  | .qualified .. | .callStar _ | .exists _ | .subquery _ => false

/-- Whether some expression of the list has such a call ({name}`Expr.hasNondeterministicCall`). -/
def Expr.anyNondeterministicCall : List Expr → Bool
  | [] => false
  | expression :: rest => expression.hasNondeterministicCall || Expr.anyNondeterministicCall rest
end

mutual
/-- The expression with each call of {name}`Expr.isNondeterministicCall` replaced by what the
call leaves to resolve: {lit}`NULL` for a call without arguments, and the argument of
{lit}`randomblob`. The result has the other errors of the walk of names and no call that SQLite
refuses. -/
def Expr.withoutNondeterministicCalls : Expr → Expr
  | .call name arguments =>
    if Expr.isNondeterministicCall name arguments then
      match arguments with
      | [argument] => argument.withoutNondeterministicCalls
      | _ => .null
    else .call name (Expr.listWithoutNondeterministicCalls arguments)
  | .compare operator left right =>
    .compare operator left.withoutNondeterministicCalls right.withoutNondeterministicCalls
  | .and left right => .and left.withoutNondeterministicCalls right.withoutNondeterministicCalls
  | .or left right => .or left.withoutNondeterministicCalls right.withoutNondeterministicCalls
  | .arithmetic operator left right =>
    .arithmetic operator left.withoutNondeterministicCalls right.withoutNondeterministicCalls
  | .concatenate left right => .concatenate left.withoutNondeterministicCalls right.withoutNondeterministicCalls
  | .not operand => .not operand.withoutNondeterministicCalls
  | .isNull operand negated => .isNull operand.withoutNondeterministicCalls negated
  | .negate operand => .negate operand.withoutNondeterministicCalls
  | .positive operand => .positive operand.withoutNondeterministicCalls
  | .cast operand typeName => .cast operand.withoutNondeterministicCalls typeName
  | .collate operand name => .collate operand.withoutNondeterministicCalls name
  | .inQuery operand index negated => .inQuery operand.withoutNondeterministicCalls index negated
  | .caseOf arguments hasBase => .caseOf (Expr.listWithoutNondeterministicCalls arguments) hasBase
  | .inList operand values negated =>
    .inList operand.withoutNondeterministicCalls (Expr.listWithoutNondeterministicCalls values) negated
  | .between operand low high negated =>
    .between operand.withoutNondeterministicCalls low.withoutNondeterministicCalls
      high.withoutNondeterministicCalls negated
  | .raise kind (some message) => .raise kind (some message.withoutNondeterministicCalls)
  | expression@(.raise _ none) | expression@.null | expression@(.numeric _) | expression@(.string _)
  | expression@(.blob _) | expression@(.parameter _) | expression@(.currentTime _) | expression@(.identifier ..)
  | expression@(.qualified ..) | expression@(.callStar _) | expression@(.exists _) | expression@(.subquery _) =>
    expression

/-- Each expression of the list without such calls ({name}`Expr.withoutNondeterministicCalls`). -/
def Expr.listWithoutNondeterministicCalls : List Expr → List Expr
  | [] => []
  | expression :: rest => expression.withoutNondeterministicCalls :: Expr.listWithoutNondeterministicCalls rest
end

end Syntax

/-- SQLite's error where a function that is not deterministic is prohibited: nothing for an
expression without such a call, whose resolution reports its own errors. Else resolve the
expression without the calls ({name}`Syntax.Expr.withoutNondeterministicCalls`): when that finds no
error, the error of the call; when it finds a restriction, that restriction; and when it finds
a prepare error, the restriction {name}`RestrictionKind.nondeterministicErrorOrder`, because
which message SQLite keeps depends on the order of the walk, also for a missing column. For example,
{lit}`changes()` alone gives the error, and {lit}`nosuch + changes()` the restriction. -/
def prohibitNondeterministic (dqs : Bool) (scope : Scope) (error : ExprError) (expression : Syntax.Expr) :
    Except ValueIssue Unit :=
  if !expression.hasNondeterministicCall then pure ()
  else match resolveOperand dqs scope {} true expression.withoutNondeterministicCalls with
    | .ok _ => throw (.prepare error)
    | .error issue@(.restriction ..) => throw issue
    | .error (.prepare _) => throw (.restriction [] .nondeterministicErrorOrder)

end Belay.Sqlite.Model
