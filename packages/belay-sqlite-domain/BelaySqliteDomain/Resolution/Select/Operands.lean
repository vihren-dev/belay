module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Errors
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.Restrictions
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.DerivedColumns
public import BelaySqliteDomain.Resolution.Select.FunctionCalls
public import BelaySqliteDomain.Resolution.Select.Functions
public import BelaySqliteDomain.Resolution.Select.QueryAffinity
public import BelaySqliteDomain.Resolution.Select.SyntaxExpressions
public import BelaySqliteDomain.Values.Exec -- shake: keep
import BelaySqliteDomain.Resolution.Select.JoinUsing -- shake: keep (Verso reference to Scope.nameOperand)

public section

set_option doc.verso true

/-! The arms of the traced operand resolution that need no recursion: a name over a scope, and the
comparisons that read the operands already resolved. Each records the decision it makes and
returns the value that follows from the same decision. -/

namespace Belay.Sqlite.Model

/-- The name that an error message gives for the column {lit}`schema.source.column`, or
{lit}`source.column` without a schema, as SQLite writes it. -/
def qualifiedName (schema : Option Identifier) (source column : Identifier) : Identifier :=
  ⟨(schema.map (·.bytes ++ [46])).getD [] ++ source.bytes ++ [46] ++ column.bytes⟩

/-- The operand of an unqualified column name over a scope, with its occurrence: the name of the
columns that {name}`Scope.resolveName` finds, the error or the fallback that {name}`missingUse`
chooses for a name no column has, or {lit}`ambiguous column name`. A name that no column has lists
{lit}`aliases` after the columns as candidates, for a place where a result alias is legal. -/
def identifierTraced (dqs : Bool) (scope : Scope) (name : Identifier) (quote : Syntax.QuoteKind)
    (aliases : List Candidate := []) : Traced ValueIssue Operand :=
  match scope.resolveName name with
  | .found _ reads => do
    Traced.record (Scope.identifierOccurrence name quote (.found (scope.bindingsAt reads)))
    Traced.lift (scope.nameRead reads)
  | .missing => do
    let use := missingUse dqs scope name quote
    Traced.record (Scope.identifierOccurrence name quote (.missing use (scope.columnCandidates ++ aliases)))
    match use with
    | .rowidName => throw (.restriction [] .rowidName)
    | .textLiteral => pure (.literal (.text name.bytes), none)
    | .booleanKeyword => pure (.literal (.integer (if name.isKeyword (bytes! "true") then 1 else 0)), none)
    | .error => throw (.prepare (.noSuchColumn name))
  | .ambiguous => do
    Traced.record (Scope.identifierOccurrence name quote (.ambiguous (scope.ambiguousCandidates name)))
    throw (.prepare (.ambiguousColumn name))

/-- The operand of a qualified column name over a scope, with the occurrences of its schema, its
source and its column. The source is recorded as the resolver selected it. -/
def qualifiedTraced (scope : Scope) (source column : Identifier) (schema : Option Identifier) :
    Traced ValueIssue Operand :=
  match scope.resolveSchemaQualified source column schema with
  | .found _ reads => do
    let bindings := scope.bindingsAt reads
    Traced.recordAll (scope.qualifierOccurrences source schema (bindings.head?.map (·.source)))
    Traced.record (Scope.columnOccurrence column (.found bindings))
    Traced.lift (scope.nameRead reads)
  | .missing => do
    let use := if rowidName column && (scope.inSchema schema).rowidSource source then MissingUse.rowidName else .error
    Traced.recordAll (scope.qualifierOccurrences source schema none)
    Traced.record (Scope.columnOccurrence column (.missing use (scope.qualifiedCandidates source schema)))
    match use with
    | .rowidName => throw (.restriction [] .rowidName)
    | .error | .textLiteral | .booleanKeyword => throw (.prepare (.noSuchColumn (qualifiedName schema source column)))
  | .ambiguous => do
    let candidates := scope.ambiguousCandidates column (some source) schema
    let chosen := match candidates with
      | .column binding :: _ => some binding.source
      | .resultAlias .. :: _ | .source _ :: _ | .catalogObject .. :: _ | [] => none
    Traced.recordAll (scope.qualifierOccurrences source schema chosen)
    Traced.record (Scope.columnOccurrence column (.ambiguous candidates))
    throw (.prepare (.ambiguousColumn (qualifiedName schema source column)))

/-- The comparison of two resolved operands: a truth test such as {lit}`x IS TRUE`
({name}`truthTest`) applies no affinity and the binary collation; any other comparison applies
{name}`comparisonAffinity` and {name}`comparisonCollation`. The comparison is recorded. -/
def compareTraced (scope : Scope) (operator : Comparison) (left right : Syntax.Expr) (a b : Operand) :
    Traced ValueIssue Operand :=
  if truthTest operator right b.1 then do
    -- x IS [NOT] TRUE is (NOT NOT x) IS [NOT] 1, and x IS [NOT] FALSE is (NOT x) IS [NOT] 1.
    let tested := if b.1.literal? == some (.integer 1) then .not (.not a.1) else .not a.1
    Traced.record (comparisonOccurrence (.operator operator) none .binary)
    pure (.compare operator none tested (.literal (.integer 1)), none)
  else do
    let affinity := comparisonAffinity a.2 b.2
    let collation := comparisonCollation scope left right
    Traced.record (comparisonOccurrence (.operator operator) affinity collation)
    pure (.compare operator affinity a.1 b.1 collation, none)

/-- {lit}`x IN (list)` over the resolved operand and list: it compares under the affinity and the
collation of {lit}`x`, but a list of one constant value with an explicit collation is
{lit}`x = +c`, as SQLite's parser reads it. The comparison is recorded. -/
def inListTraced (scope : Scope) (shapes : SubqueryShapes) (operand : Syntax.Expr) (values : List Syntax.Expr)
    (negated : Bool) (a : Operand) (resolved : Resolved.Arguments) : Traced ValueIssue Operand :=
  match values, resolved with
  | [value], .cons element .nil =>
    if value.explicitCollation.isSome && (element.lowestRead shapes).isNone &&
        !element.any Resolved.Expr.namesSubquery && !element.readsClock then do
      let collation := comparisonCollation scope operand value
      Traced.record (comparisonOccurrence .inList a.2 collation)
      let compared := .compare .eq a.2 a.1 element collation
      pure (if negated then .not compared else compared, none)
    else do
      Traced.record (comparisonOccurrence .inList a.2 (operand.collationIn scope))
      pure (.inList a.1 resolved a.2 (operand.collationIn scope) negated, none)
  | _, _ => do
    Traced.record (comparisonOccurrence .inList a.2 (operand.collationIn scope))
    pure (.inList a.1 resolved a.2 (operand.collationIn scope) negated, none)

/-- {lit}`x BETWEEN a AND b` over the resolved operands is {lit}`x >= a AND x <= b`. The two
comparisons are recorded. -/
def betweenTraced (scope : Scope) (operand low high : Syntax.Expr) (negated : Bool) (a l h : Operand) :
    Traced ValueIssue Operand := do
  let lowAffinity := comparisonAffinity a.2 l.2
  let lowCollation := comparisonCollation scope operand low
  let highAffinity := comparisonAffinity a.2 h.2
  let highCollation := comparisonCollation scope operand high
  Traced.record (comparisonOccurrence .betweenLow lowAffinity lowCollation)
  Traced.record (comparisonOccurrence .betweenHigh highAffinity highCollation)
  let both := Resolved.Expr.and (.compare .ge lowAffinity a.1 l.1 lowCollation)
    (.compare .le highAffinity a.1 h.1 highCollation)
  pure (if negated then .not both else both, none)

/-- {lit}`x IN (q)` over the resolved operand and the shape of the query's column: it compares under
{name}`comparisonAffinity` and {name}`inCollation`, which are recorded. -/
def inQueryTraced (scope : Scope) (operand : Syntax.Expr) (index : Nat) (negated : Bool) (a : Operand)
    (shape : SubqueryShape) : Traced ValueIssue Operand := do
  let affinity := comparisonAffinity a.2 shape.affinity
  let collation := inCollation scope operand shape
  Traced.record (comparisonOccurrence .inQuery affinity collation)
  pure (.inQuery a.1 index affinity collation negated, none)

/-- The {lit}`iif` argument for a {lit}`WHEN` value of a {lit}`CASE` with a base value: the
comparison of the base and the value as {lit}`=` compares them, recorded at {lit}`path`. -/
def caseWhenTraced (scope : Scope) (path : List Nat) (written : Syntax.Expr) (value : Operand)
    (operand : Syntax.Expr) (resolved : Operand) : Traced ValueIssue Resolved.Expr := do
  let affinity := comparisonAffinity value.2 resolved.2
  let collation := comparisonCollation scope written operand
  Traced.record { comparisonOccurrence .caseWhen affinity collation with path }
  pure (.compare .eq affinity value.1 resolved.1 collation)

/-! Resolution of the expressions of a query (ADR 0012, slice 1), with the name trace: names become
column positions, and each comparison keeps the affinity and collation that evaluation applies. Each
name and each comparison that the resolver decides is recorded as it is decided. -/

mutual
/-- Resolve an expression over the sources in scope, recording the occurrences that it decides.
The name-trace form of {lit}`resolveOperand`, which is its projection. An unqualified identifier is the
operand of its name ({name}`Scope.resolveName`, {name}`Scope.nameOperand`): one column,
or the coalesce of the columns that full joins merged; two columns that no join merged
are SQLite's {lit}`ambiguous column name: %s`. With none: a rowid name
({name}`rowidName`) is a model restriction when a source with visible names and a rowid is in scope
({name}`ScopeSource.hasRowid`), because SQLite reads the rowid; a name written in double quotes is a string literal when {lit}`dqs` is on;
an unquoted {lit}`TRUE` or {lit}`FALSE` is the integer 1 or 0; else it is SQLite's
{lit}`no such column: %s`, also for {lit}`[true]`, which only quotes. A qualified name {lit}`x.c` is column
{lit}`c` of the sources named {lit}`x` ({name}`Scope.resolveQualified`): one column, the
coalesce of merged columns, {lit}`ambiguous column name: x.c`, else
{lit}`no such column: x.c`. The operands of {lit}`AND`, {lit}`OR` and {lit}`NOT` must be
conditions. An aggregate gives {name}`aggregateIssue`. A numeric literal has the value of
{name}`queryNumeric`; unary minus of another expression is {lit}`0 - operand` and unary
plus keeps the value without its affinity, as SQLite generates them; a {lit}`CAST` has
the affinity of its type name. A call resolves its arguments first, then is {name}`callOperand`, as SQLite
reports the errors of the arguments before those of the function; {lit}`name(*)` other than
{lit}`count(*)` is {name}`starCallIssue`. The issue path of argument {lit}`k` is
{lit}`[1, k]`. A comparison compares under {name}`comparisonCollation`. {lit}`x COLLATE c`
is the resolved {lit}`x`, whose collation the expression that uses it decides; a name
{lit}`c` other than {lit}`BINARY`, {lit}`NOCASE` and {lit}`RTRIM` is
{name}`RestrictionKind.unknownCollation`. A subquery form names a subquery that resolution
resolved before ({name}`SubqueryShapes.find`), else it is {name}`RestrictionKind.subqueryHere`; a
scalar subquery has the affinity of its result column, {lit}`x IN (q)` compares under
{name}`comparisonAffinity` and {name}`inCollation`, and both read one result column
({name}`SubqueryShapes.column`). An aggregate whose arguments read a cell
of a query around the current one is {name}`RestrictionKind.outerAggregate`. {lit}`x IN (list)`
compares under the affinity and the collation of {lit}`x`, but a list of one constant value with an
explicit collation is {lit}`x = +c`, as SQLite's parser reads it; {lit}`x BETWEEN a AND b` is
{lit}`x >= a AND x <= b`; {lit}`CASE` is {lit}`iif` of its operands ({lit}`resolveCase`); and
{lit}`x || y` is the scalar function of the operator; a listed aggregate call
({name}`SubqueryShapes.aggregates`) that is no misuse names its aggregate by index; {lit}`RAISE`
outside a trigger's statements is {name}`ExprError.raiseOutsideTrigger`. -/
def resolveOperandTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool)
    (written : Syntax.Expr) : Traced ValueIssue Operand :=
  match written with
  | .identifier name quote => finish <| identifierTraced dqs scope name quote
  | .qualified source column schema => finish <| qualifiedTraced scope source column schema
  | .compare operator left right => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse left).under [1]
    let b ← (resolveOperandTraced dqs scope shapes misuse right).under [2]
    compareTraced scope operator left right a b
  | .collate operand name => finish <| do
    let resolved ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    if (Collation.named? name).isNone then throw (.restriction [] .unknownCollation) else pure resolved
  | .and left right => finish <| do
    let a ← Traced.condition [0] (resolveOperandTraced dqs scope shapes misuse left)
    let b ← Traced.condition [1] (resolveOperandTraced dqs scope shapes misuse right)
    pure (.and a b, none)
  | .or left right => finish <| do
    let a ← Traced.condition [0] (resolveOperandTraced dqs scope shapes misuse left)
    let b ← Traced.condition [1] (resolveOperandTraced dqs scope shapes misuse right)
    pure (.or a b, none)
  | .not operand => finish <| do
    let a ← Traced.condition [0] (resolveOperandTraced dqs scope shapes misuse operand)
    pure (.not a, none)
  | .isNull operand negated => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    pure (.isNull a.1 negated, none)
  | .arithmetic operator left right => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse left).under [1]
    let b ← (resolveOperandTraced dqs scope shapes misuse right).under [2]
    pure (.arithmetic operator a.1 b.1, none)
  | .cast operand typeName => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    let affinity := affinityOf (some typeName)
    pure (.cast affinity a.1, some affinity)
  | .numeric text => finish <| Traced.lift ((queryNumeric text false).map fun value => (.literal value, none))
  | .negate (.numeric text) => finish <| Traced.lift ((queryNumeric text true).map fun value => (.literal value, none))
  | .negate operand => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    pure (.arithmetic .subtract (.literal (.integer 0)) a.1, none)
  | .positive operand => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    pure (a.1, none)
  | .call name arguments => finish <| do
    let resolved ← resolveArgumentsTraced dqs scope shapes misuse 0 arguments
    if aggregateCall (.call name arguments) && resolved.readsUnder shapes shapes.outer then
      throw (.restriction [] .outerAggregate)
    match misuse, (Syntax.Expr.call name arguments).indexIn shapes.aggregates with
    | false, some index => pure (.aggregateValue index, none)
    | _, _ => Traced.lift (callOperand scope misuse name arguments resolved)
  | call@(.callStar name) => finish <| match misuse, call.indexIn shapes.aggregates with
    | false, some index => pure (.aggregateValue index, none)
    | _, _ => throw (if aggregateCall call then aggregateIssue misuse name else starCallIssue name)
  | .null => finish <| pure (.literal .null, none)
  | .string bytes => finish <| pure (.literal (.text bytes), none)
  | .blob bytes => finish <| pure (.literal (.blob bytes), none)
  | .currentTime keyword => finish <| pure (.now (timeKeywordNamed keyword), none)
  | .parameter number => finish <| pure (.parameter number, none)
  | .exists index => finish <| match shapes.find index with
    | some _ => pure (.exists index, none)
    | none => throw (.restriction [] .subqueryHere)
  | .subquery index => finish <| Traced.lift ((shapes.column index).map fun shape => (.subquery index, shape.affinity))
  | .inList operand values negated => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    let resolved ← resolveArgumentsTraced dqs scope shapes misuse 0 values
    inListTraced scope shapes operand values negated a resolved
  | .between operand low high negated => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    let l ← (resolveOperandTraced dqs scope shapes misuse low).under [1]
    let h ← (resolveOperandTraced dqs scope shapes misuse high).under [2]
    betweenTraced scope operand low high negated a l h
  | .caseOf operands hasBase => finish <| do
    let arguments ← resolveCaseTraced dqs scope shapes misuse hasBase none 0 operands
    pure (.scalar .iif arguments, none)
  | .concatenate left right => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse left).under [0]
    let b ← (resolveOperandTraced dqs scope shapes misuse right).under [1]
    pure (.scalar .pipes (.cons a.1 (.cons b.1 .nil)), none)
  | .raise .. => finish <| throw (.prepare .raiseOutsideTrigger)
  | .inQuery operand index negated => finish <| do
    let a ← (resolveOperandTraced dqs scope shapes misuse operand).under [0]
    let shape ← Traced.lift (shapes.column index)
    inQueryTraced scope operand index negated a shape
where
  /-- Record each successful operand after its children. Keeping the match outermost
  lets Lean select the branch before reducing the recursive computation. -/
  finish (step : Traced ValueIssue Operand) := Traced.retain (.operand scope written) step

/-- Resolve the arguments of a call in written order ({name}`resolveOperandTraced`), from
argument {lit}`index`; the issue and the occurrences of argument {lit}`k` are at {lit}`[1, k]`. -/
def resolveArgumentsTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool) (index : Nat) :
    List Syntax.Expr → Traced ValueIssue Resolved.Arguments
  | [] => pure .nil
  | argument :: rest => do
    let a ← (resolveOperandTraced dqs scope shapes misuse argument).under [1, index]
    let tail ← resolveArgumentsTraced dqs scope shapes misuse (index + 1) rest
    pure (.cons a.1 tail)

/-- Resolve the operands of {lit}`CASE` from operand {lit}`index` as the arguments of {lit}`iif`,
which gives SQLite's value of {lit}`CASE`: the base expression first when {lit}`needsBase`, which
is then {lit}`base` and not an argument; each {lit}`WHEN` value that is not the last operand,
compared with the base as {lit}`=` compares them ({name}`comparisonAffinity`,
{name}`comparisonCollation`) when there is a base, with a comparison occurrence at the value; every
other operand as it is. The issue and the occurrences of operand {lit}`k` are at {lit}`[0, k]`. -/
def resolveCaseTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool) (needsBase : Bool)
    (base : Option (Syntax.Expr × Operand)) (index : Nat) :
    List Syntax.Expr → Traced ValueIssue Resolved.Arguments
  | [] => pure .nil
  | operand :: rest => do
    let resolved ← (resolveOperandTraced dqs scope shapes misuse operand).under [0, index]
    if needsBase then resolveCaseTraced dqs scope shapes misuse false (some (operand, resolved)) (index + 1) rest
    else
      let isWhen := (index - (if base.isSome then 1 else 0)) % 2 == 0 && !rest.isEmpty
      let item ← match base, isWhen with
        | some (written, value), true => caseWhenTraced scope [0, index] written value operand resolved
        | _, _ => pure resolved.1
      let tail ← resolveCaseTraced dqs scope shapes misuse false base (index + 1) rest
      pure (.cons item tail)
end

/-! The resolution of the expressions of a query without the trace: the projections of
{lit}`resolveOperandTraced`, {lit}`resolveArgumentsTraced` and {lit}`resolveCaseTraced`. -/

/-- Resolve an expression over the sources in scope (ADR 0012, slice 1): names become column
positions, and each comparison keeps the affinity and collation that evaluation applies. This is
the projection of {name}`resolveOperandTraced`, which states every rule, so the resolved expression
and the name trace come from one decision. -/
def resolveOperand (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool)
    (expression : Syntax.Expr) : Except ValueIssue Operand :=
  (resolveOperandTraced dqs scope shapes misuse expression).drop

/-- Resolve the arguments of a call in written order, from argument {lit}`index`: the projection of
{name}`resolveArgumentsTraced`. The issue of argument {lit}`k` is at {lit}`[1, k]`. -/
def resolveArguments (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool) (index : Nat)
    (arguments : List Syntax.Expr) : Except ValueIssue Resolved.Arguments :=
  (resolveArgumentsTraced dqs scope shapes misuse index arguments).drop

/-- Resolve the operands of {lit}`CASE` from operand {lit}`index` as the arguments of {lit}`iif`: the
projection of {name}`resolveCaseTraced`. The issue of operand {lit}`k` is at {lit}`[0, k]`. -/
def resolveCase (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool) (needsBase : Bool)
    (base : Option (Syntax.Expr × Operand)) (index : Nat) (operands : List Syntax.Expr) :
    Except ValueIssue Resolved.Arguments :=
  (resolveCaseTraced dqs scope shapes misuse needsBase base index operands).drop

/-! Where SQLite reports a parameter that it prohibits (ADR 0019, D1). SQLite gives
{lit}`parameters prohibited in ...` while it walks the names of a {lit}`CHECK` constraint, a
generated column, an index expression or the filter of a partial index. Which error of the
walk SQLite reports depends on the order of the walk and on the errors before the parameter:
an error replaces an earlier message, some forms stop the walk, and a function call ends the
stop of its arguments (checked natively, 3.51.0). The model gives the parameter's error only
for an expression where the parameter is the only error that the walk can find
({lit}`Syntax.Expr.parameterOnly`), and the restriction
{lit}`parameterErrorOrder` for every other expression with a parameter. -/

/-- Whether a name resolves over the scope: {name}`resolveOperand` gives no prepare error. A
double-quoted text and the restriction of a rowid name resolve. -/
def nameResolves (dqs : Bool) (scope : Scope) (name : Syntax.Expr) : Bool :=
  match resolveOperand dqs scope {} true name with
  | .error (.prepare _) => false
  | .error (.restriction ..) | .ok _ => true

mutual
/-- Whether an expression has no form that can give another error than a parameter in
SQLite's walk of names, or that SQLite removes before the walk: each name resolves, and the
expression has no function call, time keyword, subquery, {lit}`RAISE`, qualified name,
unknown collation, {lit}`IN ()` or {lit}`AND` with a number. -/
def Syntax.Expr.parameterOnly (dqs : Bool) (scope : Scope) : Syntax.Expr → Bool
  | name@(.identifier ..) => nameResolves dqs scope name
  | .parameter _ | .null | .numeric _ | .string _ | .blob _ => true
  | .qualified .. | .call .. | .callStar _ | .currentTime _ | .exists _ | .subquery _ | .inQuery ..
  | .raise .. => false
  | .and left right =>
    !(left matches .numeric _) && !(right matches .numeric _) && left.parameterOnly dqs scope &&
      right.parameterOnly dqs scope
  | .compare _ left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.parameterOnly dqs scope && right.parameterOnly dqs scope
  | .collate operand name => (Collation.named? name).isSome && operand.parameterOnly dqs scope
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _ =>
    operand.parameterOnly dqs scope
  | .caseOf arguments _ => Syntax.Expr.listParameterOnly dqs scope arguments
  | .inList operand values _ =>
    !values.isEmpty && operand.parameterOnly dqs scope && Syntax.Expr.listParameterOnly dqs scope values
  | .between operand low high _ =>
    operand.parameterOnly dqs scope && low.parameterOnly dqs scope && high.parameterOnly dqs scope

/-- Whether each expression of the list is {name}`Syntax.Expr.parameterOnly`. -/
def Syntax.Expr.listParameterOnly (dqs : Bool) (scope : Scope) : List Syntax.Expr → Bool
  | [] => true
  | expression :: rest => expression.parameterOnly dqs scope && Syntax.Expr.listParameterOnly dqs scope rest
end

/-- SQLite's error where a parameter is prohibited: nothing for an expression without a
parameter, whose resolution reports its own errors; the error of the parameter when it is the
only error that SQLite's walk can find ({name}`Syntax.Expr.parameterOnly`); else the
restriction {name}`RestrictionKind.parameterErrorOrder`. -/
def prohibitParameter (dqs : Bool) (scope : Scope) (error : ExprError) (expression : Syntax.Expr) :
    Except ValueIssue Unit :=
  if !expression.hasParameter then pure ()
  else if expression.parameterOnly dqs scope then throw (.prepare error)
  else throw (.restriction [] .parameterErrorOrder)

end Belay.Sqlite.Model
