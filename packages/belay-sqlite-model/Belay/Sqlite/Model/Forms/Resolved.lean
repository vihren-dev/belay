module

public import Belay.Sqlite.Model.Forms.Syntax
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The resolved forms of the values of a query (ADR 0012, slice 1): scalar expressions,
aggregates, result columns and {lit}`ORDER BY` terms. Names are already column positions,
and each comparison, sort term and aggregate keeps its affinity and collation, so
evaluation needs no catalog. {lit}`QueryForm.lean` builds the query from them. -/

namespace Belay.Sqlite.Model.Resolved

mutual
/-- A scalar expression over one row of the source table. Its value is a stored
value; the comparisons and logical operators give the integers 1 and 0, or NULL. -/
inductive Expr where
  /-- The value of the column at a table position. -/
  | column (position : Nat)
  /-- A literal value, after the affinity of a comparison is applied to it. -/
  | literal (value : Value)
  /-- A comparison of two operands, with the affinity that SQLite applies to them
  ({lit}`comparisonAffinity`; none applies no conversion) and the collation that resolution
  chose for it (ADR 0014, D3), {lit}`BINARY` when none is written. -/
  | compare (operator : Comparison) (affinity : Option Affinity) (left right : Expr)
      (collation : Collation := .binary)
  /-- {lit}`AND`, with SQLite's three-valued logic. -/
  | and (left right : Expr)
  /-- {lit}`OR`, with SQLite's three-valued logic. -/
  | or (left right : Expr)
  /-- {lit}`NOT`, with SQLite's three-valued logic. -/
  | not (operand : Expr)
  /-- {lit}`IS NULL`, or {lit}`IS NOT NULL` when {lit}`negated` is true. -/
  | isNull (operand : Expr) (negated : Bool)
  /-- An arithmetic operator between two operands. -/
  | arithmetic (operator : ArithmeticOperator) (left right : Expr)
  /-- {lit}`CAST` to the affinity of the written type name. -/
  | cast (affinity : Affinity) (operand : Expr)
  /-- {lit}`COALESCE`: the first operand when it is not NULL, else the second. -/
  | coalesce (first rest : Expr)
  /-- A call of a JSON function with its arguments in written order. -/
  | json (function : JsonFunction) (arguments : Arguments)
  /-- {lit}`CURRENT_TIME`, {lit}`CURRENT_DATE` or {lit}`CURRENT_TIMESTAMP`: the statement's clock
  value as text, which evaluation computes from the clock value it is given. -/
  | now (keyword : TimeKeyword)
  /-- Parameter {lit}`number` of the statement (ADR 0019, D1): item {lit}`number` of the values
  that evaluation is given, from 1, or NULL when there is no such item. -/
  | parameter (number : Nat)
  /-- A call of {lit}`changes()`, {lit}`total_changes()` or {lit}`last_insert_rowid()` (ADR 0024,
  D2): the counter of the connection before the statement, as an integer. -/
  | counter (kind : CounterKind)
  /-- A call of a date and time function with its arguments in written order; {lit}`now`
  and a call without a time value read the clock value that evaluation is given. -/
  | date (function : DateFunction) (arguments : Arguments)
  /-- A call of a scalar function of ADR 0015 with its arguments in written order. -/
  | scalar (function : ScalarFunction) (arguments : Arguments)
  /-- {lit}`EXISTS (q)` (ADR 0018, D1): whether subquery {lit}`index` of the statement gives a
  row for the expression's row. {lit}`NOT EXISTS (q)` is {lit}`NOT` of it, as SQLite parses it. -/
  | exists (index : Nat)
  /-- {lit}`operand IN (q)`, or {lit}`NOT IN` when {lit}`negated`: whether the value of the
  operand is among the values of subquery {lit}`index`, compared under the affinity and the
  collation that resolution chose, as {lit}`=` compares them. -/
  | inQuery (operand : Expr) (index : Nat) (affinity : Option Affinity) (collation : Collation) (negated : Bool)
  /-- A scalar subquery {lit}`(q)`: the first value of the first row of subquery {lit}`index`,
  or NULL when it gives no row. -/
  | subquery (index : Nat)
  /-- {lit}`operand IN (values)`, or {lit}`NOT IN` when {lit}`negated` (ADR 0018, D2): whether the
  value of the operand is among the values, compared under the affinity and the collation of
  the operand, as SQLite compares a list. -/
  | inList (operand : Expr) (values : Arguments) (affinity : Option Affinity) (collation : Collation) (negated : Bool)
  /-- The value of aggregate {lit}`index` of the query's aggregates over the current group
  (ADR 0018, D3), as an aggregate inside an expression, such as {lit}`count(*) + 1`. -/
  | aggregateValue (index : Nat)
  deriving Repr, DecidableEq

/-- The arguments of a call in written order, as a list that is mutual with
{lit}`Expr`, so equality stays derivable and recursion stays structural. -/
inductive Arguments where
  /-- No more arguments. -/
  | nil
  /-- An argument and the arguments after it. -/
  | cons (head : Expr) (tail : Arguments)
  deriving Repr, DecidableEq
end

/-- An aggregate function of slice 1, over the rows of one group. -/
inductive Aggregate where
  /-- {lit}`COUNT(*)`: the number of rows. -/
  | countRows
  /-- {lit}`COUNT(x)`: the number of rows where the operand is not NULL. -/
  | count (operand : Expr)
  /-- {lit}`MIN(x)`: the least operand value that is not NULL under the operand's collation,
  or NULL. -/
  | min (operand : Expr) (collation : Collation := .binary)
  /-- {lit}`MAX(x)`: the greatest operand value that is not NULL under the operand's
  collation, or NULL. -/
  | max (operand : Expr) (collation : Collation := .binary)
  /-- {lit}`SUM(x)`: the sum of the operand values that are not NULL, by
  {lit}`SumState.sumValue`; it fails on an integer overflow. -/
  | sum (operand : Expr)
  /-- {lit}`AVG(x)`: the average of the operand values that are not NULL, by
  {lit}`SumState.averageValue`. -/
  | avg (operand : Expr)
  /-- {lit}`json_group_array(x)`: the JSON array of the operand values of the group in order,
  each written as {lit}`json_array` writes it, NULL as {lit}`null`; {lit}`[]` for an empty group.
  With {lit}`binary`, {lit}`jsonb_group_array`: the same array as JSONB. -/
  | jsonGroupArray (operand : Expr) (binary : Bool := false)
  /-- {lit}`json_group_object(label, value)`: the JSON object of the members of the group in
  order, the label as text up to its first NUL byte and the value as {lit}`json_object` writes
  it; a row with a NULL label adds no member; {lit}`{}` for an empty group. With {lit}`binary`,
  {lit}`jsonb_group_object`: the same object as JSONB. -/
  | jsonGroupObject (label value : Expr) (binary : Bool := false)
  /-- {lit}`group_concat(x [, separator])` and {lit}`string_agg(x, separator)`: the text of the
  operand values that are not NULL, in the order of the group's rows, each after the first
  preceded by the separator of its own row ({lit}`,` without a separator, nothing for a NULL
  one); NULL when every value is NULL. -/
  | groupConcat (operand : Expr) (separator : Option Expr)
  /-- {lit}`total(x)`: the sum of the operand values that are not NULL as a REAL, by
  {lit}`SumState.totalValue`; {lit}`0.0` for an empty group, and it never fails. -/
  | total (operand : Expr)
  deriving Repr, DecidableEq

/-- The aggregate when it is {lit}`min` or {lit}`max`, which can decide the row of a group
({lit}`Query.deciding`); {lean}`(none : Option Aggregate)` for every other aggregate. -/
def Aggregate.minOrMax : Aggregate → Option Aggregate
  | aggregate@(.min ..) | aggregate@(.max ..) => some aggregate
  | .countRows | .count _ | .sum _ | .avg _ | .jsonGroupArray .. | .jsonGroupObject .. | .groupConcat .. | .total _ => none

/-- Whether an aggregate can fail while the statement runs: {lit}`SUM`, on an integer
overflow. -/
def Aggregate.canFail : Aggregate → Bool
  | .sum _ => true
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject .. | .groupConcat .. | .total _ => false

/-- One result column: an expression over a row, or, in an aggregate query, an
aggregate over a group or an expression over the group's first row, which
{lit}`resolve` admits only when the expression uses only grouping terms. -/
inductive Output where
  /-- An expression over the row, or over the first row of a group. -/
  | scalar (expression : Expr)
  /-- An aggregate over the rows of a group. -/
  | aggregate (aggregate : Aggregate)
  deriving Repr, DecidableEq

/-- Whether a result column can fail while the statement runs: an aggregate that
{name}`Aggregate.canFail`. -/
def Output.canFail : Output → Bool
  | .aggregate function => function.canFail
  | .scalar _ => false

/-- The value that one {lit}`ORDER BY` term sorts by: an expression over the source
row (only in a query that is not an aggregate query), or a result column. -/
inductive SortKey where
  /-- An expression over the source row. -/
  | expression (expression : Expr)
  /-- The result column at a zero-based index. -/
  | output (index : Nat)
  deriving Repr, DecidableEq

/-- One {lit}`ORDER BY` term: the value it sorts by, whether it is {lit}`DESC`, and the
collation of its expression ({lit}`BINARY` when none applies). -/
structure SortTerm where
  /-- The value the term sorts by. -/
  key : SortKey
  /-- Whether the term is {lit}`DESC`. -/
  descending : Bool := false
  /-- The collation of the term's expression. -/
  collation : Collation := .binary
  deriving Repr, DecidableEq

/-! Structural traversal lets catalog checks inspect column references before an evaluator is available. -/


mutual
/-- Whether the test holds for the expression or for one of its subexpressions, at any
depth, including the arguments of calls. The expressions of a subquery are not parts of the
expression that names it: they are in the statement's list of subqueries. -/
def Expr.any (test : Expr → Bool) : Expr → Bool
  | expression@(.column _) | expression@(.literal _) | expression@(.now _) | expression@(.exists ..)
  | expression@(.aggregateValue _) | expression@(.parameter _) | expression@(.counter _)
  | expression@(.subquery _) => test expression
  | expression@(.compare _ _ left right _) | expression@(.and left right) | expression@(.or left right)
  | expression@(.arithmetic _ left right) | expression@(.coalesce left right) =>
    test expression || left.any test || right.any test
  | expression@(.not operand) | expression@(.isNull operand _) | expression@(.cast _ operand)
  | expression@(.inQuery operand ..) =>
    test expression || operand.any test
  | expression@(.json _ arguments) | expression@(.date _ arguments) | expression@(.scalar _ arguments) =>
    test expression || arguments.any test
  | expression@(.inList operand values ..) => test expression || operand.any test || values.any test

/-- Whether the test holds for one of the arguments or their subexpressions
({name}`Expr.any`). -/
def Arguments.any (test : Expr → Bool) : Arguments → Bool
  | .nil => false
  | .cons head tail => head.any test || tail.any test
end

/-- Whether the expression itself is the column at the position; its parts are not
inspected. -/
def Expr.isColumn (position : Nat) : Expr → Bool
  | .column read => read == position
  | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself is a column at the position or after it; its parts are
not inspected. -/
def Expr.isColumnFrom (width : Nat) : Expr → Bool
  | .column read => read ≥ width
  | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression reads only columns below the width. -/
def Expr.readsBelow (width : Nat) (expression : Expr) : Bool := !expression.any (Expr.isColumnFrom width)

/-- Whether the expression reads the column at the position anywhere. -/
def Expr.readsColumn (position : Nat) (expression : Expr) : Bool := expression.any (Expr.isColumn position)

/-- The positions below the width that the expression reads, in increasing order. For
example the expression {lit}`a + c` over the columns {lit}`a, b, c` reads {lean}`[0, 2]`. -/
def Expr.reads (width : Nat) (expression : Expr) : List Nat :=
  (List.range width).filter expression.readsColumn

/-! The one-node predicates identify features such as JSON calls.
{lit}`Expr.readsRunValue` uses {lit}`Expr.any` to search the whole expression
for parameters and counters whose values are known only at run time. -/


/-- Whether the expression itself is a JSON call; its parts are not inspected. Use it with
{name}`Expr.any` to find a JSON call at any depth. -/
def Expr.isJsonCall : Expr → Bool
  | .json .. => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself is a call that can fail or give a value that the model
does not describe: a JSON call, or a scalar function that {name}`ScalarFunction.canFail`; its
parts are not inspected. Use it with {name}`Expr.any`. -/
def Expr.isFallibleCall : Expr → Bool
  | .json .. => true
  | .scalar function _ => function.canFail
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .now _ | .date .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself names a subquery of the statement: {lit}`EXISTS`, {lit}`IN`
of a subquery or a scalar subquery; its parts are not inspected. Use it with {name}`Expr.any`. -/
def Expr.namesSubquery : Expr → Bool
  | .exists _ | .inQuery .. | .subquery _ => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself is a date and time function call; its parts are not
inspected. -/
def Expr.isDateCall : Expr → Bool
  | .date .. => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .json .. | .now _ | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself is {lit}`CURRENT_TIME`, {lit}`CURRENT_DATE` or
{lit}`CURRENT_TIMESTAMP`; its parts are not inspected. -/
def Expr.isNow : Expr → Bool
  | .now _ => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .json .. | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself is a call of {lit}`changes()`, {lit}`total_changes()` or
{lit}`last_insert_rowid()`; its parts are not inspected. Use it with {name}`Expr.any` to find a
read of a connection counter at any depth. -/
def Expr.isCounter : Expr → Bool
  | .counter _ => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _ | .parameter _ => false

/-- Whether the expression itself is a parameter or a call of a counter function; its parts are
not inspected. -/
def Expr.isRunValue : Expr → Bool
  | .parameter _ | .counter _ => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList ..
  | .aggregateValue _ => false

/-- Whether the expression reads a parameter (ADR 0019, D1) or a counter (ADR 0024, D2)
anywhere: its value is known only when the statement runs, so resolution does not compute it. -/
def Expr.readsRunValue (expression : Expr) : Bool := expression.any Expr.isRunValue

/-! Which resolved expressions read the statement's clock (ADR 0012, amendment 5, slice
6e2; ADR 0013, D6). Evaluation takes the clock value as a parameter; this classifier
tells which expressions can depend on it, so that a script without them has one outcome
for every clock assignment ({lit}`SqlExecution.lean`). -/


/-- The time value argument of a call, if any: the second argument of {lit}`strftime`, whose
first argument is the format, and the first argument of each other function. -/
def DateFunction.timeValue : DateFunction → Arguments → Option Expr
  | .strftime, .cons _ (.cons value _) => some value
  | .strftime, .cons _ .nil | .strftime, .nil => none
  | .date, arguments | .time, arguments | .datetime, arguments | .julianday, arguments
  | .unixepoch, arguments => match arguments with
    | .cons value _ => some value
    | .nil => none

/-- Whether a call may read {lit}`now` from the statement's clock: it has no time value,
or its time value is not a literal that the model sees is no clock form
({name}`namesClock`). A time value from a column or another expression may be
{lit}`now`, so it reads the clock, and so may a parameter's value. -/
def DateFunction.readsNow (function : DateFunction) (arguments : Arguments) : Bool :=
  match function.timeValue arguments with
  | some (.literal value) => namesClock value
  | none | some (.column _) | some (.compare ..) | some (.and ..) | some (.or ..) | some (.not _)
  | some (.isNull ..) | some (.arithmetic ..) | some (.cast ..) | some (.coalesce ..) | some (.json ..)
  | some (.now _) | some (.date ..) | some (.scalar ..) | some (.exists ..) | some (.inQuery ..) | some (.inList ..) | some (.aggregateValue _)
  | some (.subquery _) | some (.parameter _) | some (.counter _) => true

/-- Whether the expression itself reads the clock; its parts are not inspected: a time
keyword, or a date and time function that may read {lit}`now`
({name}`DateFunction.readsNow`). Use it with {name}`Expr.any`. A subquery's own expressions
are in the statement's list of subqueries, which {lit}`Statement.clockExpressions` reads. -/
def Expr.readsClockHere : Expr → Bool
  | .now _ => true
  | .date function arguments => function.readsNow arguments
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .json .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _
  | .parameter _ | .counter _ => false

/-- Whether the expression or one of its parts reads the clock
({name}`Expr.readsClockHere`). -/
def Expr.readsClock (expression : Expr) : Bool := expression.any Expr.readsClockHere

/-! This predicate lets statement analysis recognize counter reads without evaluating the expression. -/


/-- Whether the expression itself is a call of the counter function of the kind; its parts are
not inspected. Use it with {name}`Expr.any`. -/
def Expr.readsCounterHere (kind : CounterKind) : Expr → Bool
  | .counter other => other = kind
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList ..
  | .aggregateValue _ | .parameter _ => false

/-! These forms describe the rows of a pragma independently of the database that supplies them. -/


/-- The rows of a pragma. For example, {lean}`PragmaRows.fixed 1 [[.integer 1]]` is the row of
{lit}`PRAGMA foreign_keys` with foreign keys on. -/
inductive PragmaRows where
  /-- Rows that resolution computes from the catalog, each with {lit}`width` cells: the rows
  of {lit}`PRAGMA table_info`, of {lit}`PRAGMA foreign_key_list` and of the query of a
  setting. -/
  | fixed (width : Nat) (rows : List (List Value))
  /-- The rows of {lit}`PRAGMA integrity_check` or, with {lit}`quick`, of
  {lit}`PRAGMA quick_check`, which the run computes from the stored rows: at most {lit}`limit`
  rows (100 for 0), for the table at the catalog position {lit}`table`, or for every table with
  {lean}`(none : Option Nat)`. Each row has one cell. -/
  | check (quick : Bool) (limit : Nat) (table : Option Nat)
  /-- The rows of {lit}`PRAGMA foreign_key_check`, which the run computes from the stored rows:
  for the table at the catalog position {lit}`table`, or for every table with
  {lean}`(none : Option Nat)`. Each row has four cells. -/
  | foreignKeyCheck (table : Option Nat)
  deriving Repr, DecidableEq

/-! Resolved query data lets the catalog represent expressions without importing query execution. -/


/-- The kind of a resolved join: inner, or left, right or full outer. -/
inductive JoinKind where
  /-- An inner join: the rows of the product for which the condition is true. -/
  | inner
  /-- A left outer join: the inner join, and each left row that no right row matches,
  with NULL in every right column. -/
  | left
  /-- A right outer join: the inner join, and each right row that no row of the left
  input matches, with NULL in every column of the left input. -/
  | right
  /-- A full outer join: the inner join and the added rows of both a left and a right
  join. -/
  | full
  deriving Repr, DecidableEq

/-- A source of a {lit}`FROM` clause (ADR 0013, D5): a table, a table of the initial database, a {lit}`json_each(json [, path])`
call whose arguments read the joined row before it, a subquery, or the rows of a pragma
(ADR 0019, D2). -/
inductive Source where
  /-- The table at the catalog position, with its rows in rowid order. -/
  | table (position : Nat)
  /-- The table at the position of the catalog of the fixed initial database, with its rows in
  rowid order: {lit}`before.t` in a two-state query (ADR 0017, S6). It never reads the current
  database, whatever the names and positions of its tables. -/
  | initialTable (position : Nat)
  /-- {lit}`json_each` with its JSON argument and optional path, over the row before it
  (ADR 0012, amendment 5, slice 6d). -/
  | each (json : Expr) (path : Option Expr)
  /-- The result rows of query {lit}`index` in the statement's indexed query list, with
  {lit}`width` result columns. It reads the enclosing query's outer cells, not sibling sources. -/
  | subquery (index width : Nat)
  /-- The rows of a pragma ({name}`PragmaRows`), as {lit}`PRAGMA table_info(t)` or
  {lit}`pragma_table_info('t')` gives them. -/
  | pragma (rows : PragmaRows)
  deriving Repr, DecidableEq

/-- One source of {lit}`FROM` in written order: how it joins the row so far, the source,
and its {lit}`ON` condition over the row so far and its cells; {lean}`(none : Option Expr)`
for no condition. The first source is an inner join without a condition. -/
structure QuerySource where
  /-- The kind of the join with the sources before it. -/
  kind : JoinKind
  /-- The source. -/
  source : Source
  /-- The {lit}`ON` condition, over the cells of the sources up to this one. -/
  condition : Option Expr
  deriving Repr, DecidableEq

/-- The terms of a resolved compound {lit}`SELECT` (ADR 0019, D3), each a query of the
statement's list of subqueries by its index: the left-most term, each operator with the term on
its right from left to right, and the collation of each result column. Two rows are equal when
each column compares equal under its collation, NULL equal to NULL; the collation of a column is
that of the left-most term whose expression has one, {lit}`BINARY` when none has one. -/
structure Compound where
  /-- The index of the left-most term. -/
  first : Nat
  /-- Each operator with the index of the term on its right, from left to right. -/
  rest : List (CompoundOperator × Nat)
  /-- The collation of each result column. -/
  collations : List Collation
  deriving Repr, DecidableEq

/-- A resolved {lit}`SELECT`: its sources, the {lit}`WHERE` condition, whether it is an
aggregate query with its grouping terms, the result columns with their names, the
{lit}`ORDER BY` terms with a flag for {lit}`DESC`, and the window: literal values, or the
numbers of the parameters that give them when the query runs. Use
{lean}`(none : Option Nat)` for no {lit}`LIMIT`. -/
structure Query where
  /-- The sources of {lit}`FROM` in written order; empty for a {lit}`SELECT` without
  {lit}`FROM`, whose source is one row with no columns. An expression names a cell by its
  position in the concatenated row of all sources. -/
  sources : List QuerySource
  /-- The {lit}`WHERE` condition, or {lean}`(none : Option Expr)` for every row. -/
  filter : Option Expr
  /-- Whether the query is an aggregate query: it has {lit}`GROUP BY` or an aggregate. -/
  aggregate : Bool
  /-- The {lit}`GROUP BY` terms, each with the collation that decides when two values are one
  group; empty for one group of all rows. -/
  groupBy : List (Expr × Collation)
  /-- The result columns, in order. -/
  columns : List Output
  /-- The name of each result column. -/
  names : List String
  /-- The {lit}`ORDER BY` terms. -/
  orderBy : List SortTerm
  /-- The number of rows that a literal {lit}`OFFSET` skips; zero without {lit}`OFFSET` and
  with {lit}`OFFSET ?`. -/
  offset : Nat
  /-- The literal {lit}`LIMIT`, or {lean}`(none : Option Nat)` for no limit and with
  {lit}`LIMIT ?`. -/
  limit : Option Nat
  /-- The number of the parameter of {lit}`LIMIT ?`, or {lean}`(none : Option Nat)` for a literal
  or no {lit}`LIMIT`. When the query runs, the value bound to the parameter replaces
  the literal {lit}`limit` ({lit}`Query.bindWindow`). -/
  limitParameter : Option Nat := none
  /-- The number of the parameter of {lit}`OFFSET ?`, or {lean}`(none : Option Nat)` for a
  literal or no {lit}`OFFSET`. When the query runs, the value bound to the parameter replaces
  the literal {lit}`offset` ({lit}`Query.bindWindow`). -/
  offsetParameter : Option Nat := none
  /-- The number of cells of the row of the queries around a subquery, which come before its
  own cells (ADR 0018, D1); {lean}`0` for the query of a statement. -/
  outer : Nat := 0
  /-- The aggregates that the query's expressions name by index ({lit}`Expr.aggregateValue`),
  computed over each group (ADR 0018, D3); empty when no expression names one. -/
  aggregates : List Aggregate := []
  /-- The {lit}`HAVING` condition over each group, or {lean}`(none : Option Expr)` without it. -/
  having : Option Expr := none
  /-- The collation of each result column of {lit}`SELECT DISTINCT`, under which equal rows are
  one row; {lean}`(none : Option (List Collation))` without {lit}`DISTINCT`. -/
  distinct : Option (List Collation) := none
  /-- The terms of a compound {lit}`SELECT` ({name}`Compound`), or
  {lean}`(none : Option Compound)` for one {lit}`SELECT`. A compound query has no sources, no
  filter and no columns of its own; its rows are those of its terms, its names those of the
  left-most term, and its {lit}`ORDER BY` terms name result columns. -/
  compound : Option Compound := none
  /-- The deciding call of an aggregate query (ADR 0030, D5): the last distinct {lit}`min` or
  {lit}`max` call in the order result columns, {lit}`ORDER BY`, {lit}`HAVING`, where a call that
  is written again counts at its first place. The row of a group is the first row that gives
  this call's result ({lit}`Query.groupRow`). Use {lean}`(none : Option Aggregate)` for a query
  without {lit}`min` and {lit}`max`. -/
  deciding : Option Aggregate := none
  /-- The result columns, by position, that give the value of their associated grouping term on
  the first row of the group instead of reading the row of the group (ADR 0030, D5). Resolution
  lists them only for a query with a deciding call, because without one the row of the group is
  its first row. Use {lean}`([] : List Nat)` when no result column is associated. -/
  firstRowColumns : List Nat := []
  deriving Repr, DecidableEq

/-! These helpers inspect resolved sources and queries so callers can tell which
tables and database states a query reads without evaluating it. -/


/-- Whether the source is {lit}`json_each`. -/
def Source.isEach : Source → Bool
  | .each .. => true
  | .table _ | .initialTable _ | .subquery .. | .pragma _ => false

/-- Whether the source reads the fixed initial database of a two-state query
({name}`Source.initialTable`). -/
def Source.isInitial : Source → Bool
  | .initialTable _ => true
  | .table _ | .each .. | .subquery .. | .pragma _ => false

/-- Whether the source reads the rows of the current database: a table, or the rows of a table-valued
pragma over it. The sources {lit}`json_each` and a derived table read only the rows so far and the
subqueries, and a table of the initial database never reads the current database. -/
def Source.readsCurrent : Source → Bool
  | .table _ | .pragma _ => true
  | .initialTable _ | .each .. | .subquery .. => false

/-- The first source of a {lit}`FROM`: the table at the catalog position, as an inner join
without a condition. -/
def QuerySource.first (position : Nat) : QuerySource := { kind := .inner, source := .table position, condition := none }

/-- The indexes of the terms of a compound, from left to right. -/
def Compound.terms (compound : Compound) : List Nat :=
  compound.first :: compound.rest.map (·.2)

/-- Whether a query reads the table at the catalog position directly, as one of its sources. -/
def Query.readsTable (position : Nat) (query : Query) : Bool :=
  query.sources.any (·.source == .table position)

/-- Whether a query has a source in the initial database ({name}`Source.isInitial`). The
subqueries of a statement are separate queries; {lit}`Statement.readsInitial` collects them. -/
def Query.readsInitial (query : Query) : Bool :=
  query.sources.any (·.source.isInitial)

/-- Whether a query has a source in the current database ({name}`Source.readsCurrent`). -/
def Query.readsCurrent (query : Query) : Bool :=
  query.sources.any (·.source.readsCurrent)

/-! The rows of a pragma as a source of {lit}`FROM` (ADR 0019, D2). A pragma statement is a
query over such a source, and so are the table-valued forms {lit}`pragma_table_info('t')` and
{lit}`pragma_foreign_key_list('t')`, so that both forms have one meaning. -/


/-- The number of cells of each row of the pragma. -/
def PragmaRows.width : PragmaRows → Nat
  | .fixed width _ => width
  | .check .. => 1
  | .foreignKeyCheck _ => 4

/-! The resolved form of the {lit}`ON CONFLICT` clauses of INSERT (ADR 0012, amendment
4, slice 5c): each target is the column positions of one key of the table, and the
expressions of {lit}`DO UPDATE` read the existing row followed by the proposed row
({lit}`excluded`), so a column position below the table's width reads the existing row
and the same position plus the width reads the proposed row. -/


/-- What a resolved {lit}`ON CONFLICT` clause does with a row that conflicts. -/
inductive ConflictAction where
  /-- {lit}`DO NOTHING`: skip the row. -/
  | nothing
  /-- {lit}`DO UPDATE`: set each table position to its expression, when the optional
  filter is true, on the existing row followed by the proposed row. -/
  | update (assignments : List (Nat × Expr)) (filter : Option Expr)
  deriving Repr, DecidableEq

/-- One resolved {lit}`ON CONFLICT` clause: the column positions of the key that its
target names, in key order, or {lean}`(none : Option (List Nat))` for a clause without
target, which handles a conflict on any key; and its action. -/
structure ConflictClause where
  /-- The key of the target, or none. -/
  target : Option (List Nat)
  /-- The action. -/
  action : ConflictAction
  deriving Repr, DecidableEq

/-- The algorithm that applies to each constraint of an INSERT: the statement's
{lit}`OR` algorithm, else the constraint's own, else ABORT. {lit}`keys` has one entry for
each key of the statement, in its order, and {lit}`notNull` one for each column. A
position without an entry is ABORT. A CHECK constraint has no algorithm of its own, so
{lit}`check` is the statement's, else ABORT (ADR 0014, D2). -/
structure ConflictPolicy where
  /-- The algorithm of each key. -/
  keys : List ConflictAlgorithm
  /-- The algorithm of the NOT NULL constraint of each column. -/
  notNull : List ConflictAlgorithm
  /-- The algorithm of every CHECK constraint; omit it for ABORT. -/
  check : ConflictAlgorithm := .abort
  deriving Repr, DecidableEq

end Belay.Sqlite.Model.Resolved

/-! Integer literal recognition in SQL syntax. -/

namespace Belay.Sqlite.Model

/-- The value of an integer literal, possibly negated; {lean}`(none : Option Int)`
for any other expression. -/
def integerLiteral : Syntax.Expr → Option Int
  | .numeric text => (numericValue text false).integer?
  | .negate operand => match operand with
    | .numeric text => (numericValue text true).integer?
    | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .negate _ | .positive _
    | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
    | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
    | .concatenate .. | .raise .. => none
  | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .positive _ | .compare ..
  | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
    | .concatenate .. | .raise .. => none

end Belay.Sqlite.Model

/-! Source edits describe the text changes needed when a schema object is renamed. -/

namespace Belay.Sqlite.Model.Syntax

/-- The name as it stands in a text with the quote: the quote characters around it, and a quote
character in the name doubled. For example, {lean}`Identifier.ofString "a\"b"` in double quotes is
{lit}`"a""b"`. -/
def QuoteKind.render (quote : QuoteKind) (name : String) : String :=
  match quote with
  | .none => name
  | .double => "\"" ++ name.replace "\"" "\"\"" ++ "\""
  | .bracket => "[" ++ name ++ "]"
  | .backtick => "`" ++ name.replace "`" "``" ++ "`"
  | .single => "'" ++ name.replace "'" "''" ++ "'"

end Belay.Sqlite.Model.Syntax
