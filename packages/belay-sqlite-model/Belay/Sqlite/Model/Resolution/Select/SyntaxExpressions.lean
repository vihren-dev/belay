module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Equality of expressions as written, by structural recursion, so that the kernel reduces it
in the proofs of conformance cases. The derived {lit}`BEq` of {lit}`Syntax.Expr`, a nested
inductive type, is not structural, and the kernel cannot reduce it. Resolution compares the
aggregate calls of a query with it (ADR 0018, D3). -/

namespace Belay.Sqlite.Model

/-- The index of the first expression of the list that is the same as the given one
({name}`Syntax.Expr.same`), if any. -/
def Syntax.Expr.indexIn (expression : Syntax.Expr) (list : List Syntax.Expr) : Option Nat :=
  list.findIdx? (·.same expression)

/-- The expressions of the list without the later copies of an expression
({name}`Syntax.Expr.same`), in order. -/
def Syntax.Expr.distinctList (list : List Syntax.Expr) : List Syntax.Expr :=
  list.foldl (fun kept expression => if kept.any (·.same expression) then kept else kept ++ [expression]) []

/-! Whether syntax as written has a parameter (ADR 0019, D1). SQLite refuses a parameter in a
{lit}`CHECK` constraint, a generated column, an index expression, the {lit}`WHERE` of a partial
index and anywhere in a trigger, so resolution reads it from the syntax before it resolves
names. The subqueries of a statement are in its list of subqueries, so each test reads them
there. -/

namespace Syntax

mutual
/-- Whether an expression has a parameter anywhere in it. -/
def Expr.hasParameter : Expr → Bool
  | .parameter _ => true
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.hasParameter || right.hasParameter
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ | .inQuery operand .. => operand.hasParameter
  | .call _ arguments | .caseOf arguments _ => Expr.anyParameter arguments
  | .inList operand values _ => operand.hasParameter || Expr.anyParameter values
  | .between operand low high _ => operand.hasParameter || low.hasParameter || high.hasParameter
  | .raise _ (some message) => message.hasParameter
  | .raise _ none | .null | .numeric _ | .string _ | .blob _ | .currentTime _ | .identifier .. | .qualified ..
  | .callStar _ | .exists _ | .subquery _ => false

/-- Whether some expression of the list has a parameter ({name}`Expr.hasParameter`). -/
def Expr.anyParameter : List Expr → Bool
  | [] => false
  | expression :: rest => expression.hasParameter || Expr.anyParameter rest
end

/-- Whether an optional expression has a parameter. -/
def Expr.optionParameter : Option Expr → Bool
  | some expression => expression.hasParameter
  | none => false

/-- Whether a result column has a parameter; {lit}`*` and {lit}`source.*` have none. -/
def ResultColumn.hasParameter : ResultColumn → Bool
  | .expression value _ _ => value.hasParameter
  | .star | .sourceStar _ => false

/-- Whether the arguments of a table-valued function have a parameter. -/
def TableReference.hasParameter (reference : TableReference) : Bool :=
  (reference.arguments.map Expr.anyParameter).getD false

/-- Whether a join has a parameter, in its table or its {lit}`ON` condition. -/
def Join.hasParameter (join : Join) : Bool :=
  join.source.hasParameter || Expr.optionParameter join.condition

/-- Whether the clauses of a query have a parameter: its result columns, sources, joins,
{lit}`WHERE`, {lit}`GROUP BY`, {lit}`HAVING`, {lit}`ORDER BY`, {lit}`LIMIT` and {lit}`OFFSET`. -/
def queryHasParameter (columns : List ResultColumn) (source : Option TableReference) (joins : List Join)
    (filter : Option Expr) (groupBy : List Expr) (having : Option Expr) (orderBy : List OrderTerm)
    (limit offset : Option Expr) : Bool :=
  columns.any ResultColumn.hasParameter || (source.map TableReference.hasParameter).getD false ||
    joins.any Join.hasParameter || Expr.optionParameter filter || Expr.anyParameter groupBy ||
    Expr.optionParameter having || Expr.anyParameter (orderBy.map (·.expression)) ||
    Expr.optionParameter limit || Expr.optionParameter offset

/-- Whether a subquery has a parameter in its clauses ({name}`queryHasParameter`). -/
def Subquery.hasParameter (query : Subquery) : Bool :=
  queryHasParameter query.columns query.source query.joins query.filter query.groupBy query.having query.orderBy
    query.limit query.offset

/-- Whether assignments of {lit}`SET` have a parameter in their values. -/
def assignmentsHaveParameter (assignments : List (Identifier × Expr)) : Bool :=
  Expr.anyParameter (assignments.map (·.2))

/-- Whether an {lit}`ON CONFLICT` clause has a parameter in its {lit}`DO UPDATE`. -/
def ConflictClause.hasParameter (clause : ConflictClause) : Bool :=
  match clause.action with
  | .update assignments filter => assignmentsHaveParameter assignments || Expr.optionParameter filter
  | .nothing => false

/-- Whether a statement of a trigger's body has a parameter, also in its subqueries. -/
def BodyStatement.hasParameter : BodyStatement → Bool
  | .insert _ _ rows conflicts _ subqueries =>
    rows.any Expr.anyParameter || conflicts.any ConflictClause.hasParameter || subqueries.any Subquery.hasParameter
  | .update _ assignments filter subqueries =>
    assignmentsHaveParameter assignments || Expr.optionParameter filter || subqueries.any Subquery.hasParameter
  | .delete _ filter subqueries => Expr.optionParameter filter || subqueries.any Subquery.hasParameter
  | .select columns source joins filter groupBy orderBy limit offset subqueries having _ =>
    queryHasParameter columns source joins filter groupBy having orderBy limit offset ||
      subqueries.any Subquery.hasParameter

/-! Copy indexed query syntax into a different statement list. Common table expressions
need a copy for each use because each use can have different enclosing column bindings. -/

mutual
/-- Change every query index in an expression with {lit}`index`, keeping all other syntax.
The callback can fail when an index does not belong to the copied query. Use
{lean}`(fun i => some i)` to validate without changing indexes. -/
def Expr.reindexM [Monad m] (index : Nat → m Nat) : Expr → m Expr
  | .negate operand => do return .negate (← operand.reindexM index)
  | .positive operand => do return .positive (← operand.reindexM index)
  | .compare operator left right => do return .compare operator (← left.reindexM index) (← right.reindexM index)
  | .and left right => do return .and (← left.reindexM index) (← right.reindexM index)
  | .or left right => do return .or (← left.reindexM index) (← right.reindexM index)
  | .not operand => do return .not (← operand.reindexM index)
  | .isNull operand negated => do return .isNull (← operand.reindexM index) negated
  | .call name arguments => do return .call name (← Expr.reindexListM index arguments)
  | .arithmetic operator left right => do return .arithmetic operator (← left.reindexM index) (← right.reindexM index)
  | .cast operand typeName => do return .cast (← operand.reindexM index) typeName
  | .collate operand name => do return .collate (← operand.reindexM index) name
  | .exists child => do return .exists (← index child)
  | .inQuery operand child negated => do return .inQuery (← operand.reindexM index) (← index child) negated
  | .subquery child => do return .subquery (← index child)
  | .inList operand values negated => do return .inList (← operand.reindexM index) (← Expr.reindexListM index values) negated
  | .between operand low high negated => do return .between (← operand.reindexM index) (← low.reindexM index) (← high.reindexM index) negated
  | .caseOf operands hasBase => do return .caseOf (← Expr.reindexListM index operands) hasBase
  | .concatenate left right => do return .concatenate (← left.reindexM index) (← right.reindexM index)
  | .raise kind (some message) => do return .raise kind (some (← message.reindexM index))
  | .null => pure .null
  | .numeric text => pure (.numeric text)
  | .string bytes => pure (.string bytes)
  | .blob bytes => pure (.blob bytes)
  | .parameter number => pure (.parameter number)
  | .currentTime keyword => pure (.currentTime keyword)
  | .identifier name quote => pure (.identifier name quote)
  | .qualified source column schema => pure (.qualified source column schema)
  | .callStar name => pure (.callStar name)
  | .raise kind none => pure (.raise kind none)

/-- Change query indexes in a list of expressions with {name}`Expr.reindexM`.
An empty list stays empty. -/
def Expr.reindexListM [Monad m] (index : Nat → m Nat) : List Expr → m (List Expr)
  | [] => do return []
  | first :: rest => do return (← first.reindexM index) :: (← Expr.reindexListM index rest)
end

/-- Change all query indexes in an expression with a total function. This is the pure
form of {name}`Expr.reindexM`; use {lean}`id` to keep the indexes. -/
def Expr.reindex (index : Nat → Nat) (expression : Expr) : Expr :=
  Id.run (expression.reindexM (pure ∘ index))

/-- Change the query indexes of a result expression. Stars retain their written names, and an
expression keeps its text without the name tokens, which name the subqueries of the original list. -/
def ResultColumn.reindexM [Monad m] (index : Nat → m Nat) : ResultColumn → m ResultColumn
  | .expression value alias text => do
    -- The name tokens of the text name the subqueries of the original list, so a copy for another
    -- list keeps only the text; the copy serves resolution and is never rewritten.
    return .expression (← value.reindexM index) alias text.text
  | .star => pure .star
  | .sourceStar source => pure (.sourceStar source)

/-- Change the query indexes of a FROM source and of its function arguments.
Names and aliases retain their written spelling. -/
def TableReference.reindexM [Monad m] (index : Nat → m Nat) (reference : TableReference) : m TableReference := do
  return { reference with
    query := ← reference.query.mapM index
    arguments := ← reference.arguments.mapM (Expr.reindexListM index) }

/-- Change query indexes in all clauses and in the parent link of a query.
The callback can reject references that do not belong to the copied query. -/
def Subquery.reindexM [Monad m] (index : Nat → m Nat) (query : Subquery) : m Subquery := do
  let joins ← query.joins.mapM fun join => do
    return { join with
      source := ← join.source.reindexM index
      condition := ← join.condition.mapM (Expr.reindexM index) }
  let orderBy ← query.orderBy.mapM fun term => do
    return { term with expression := ← term.expression.reindexM index }
  let compound ← query.compound.mapM fun terms => do
    let rest ← terms.rest.mapM fun (operator, child) => do return (operator, ← index child)
    return { first := ← index terms.first, rest : Compound }
  return { query with
    columns := ← query.columns.mapM (ResultColumn.reindexM index)
    source := ← query.source.mapM (TableReference.reindexM index)
    joins
    filter := ← query.filter.mapM (Expr.reindexM index)
    groupBy := ← Expr.reindexListM index query.groupBy
    orderBy
    limit := ← query.limit.mapM (Expr.reindexM index)
    offset := ← query.offset.mapM (Expr.reindexM index)
    parent := ← query.parent.mapM index
    having := ← query.having.mapM (Expr.reindexM index)
    compound }

end Syntax

end Belay.Sqlite.Model
