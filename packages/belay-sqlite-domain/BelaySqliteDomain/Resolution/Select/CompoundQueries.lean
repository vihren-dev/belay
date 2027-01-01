module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Errors
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.Restrictions
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.DerivedColumns
public import BelaySqliteDomain.Values.Exec -- shake: keep
import BelaySqliteDomain.Resolution.Select.Aggregates
import BelaySqliteDomain.Resolution.Select.FunctionCalls
import BelaySqliteDomain.Resolution.Select.Operands
import BelaySqliteDomain.Resolution.Select.ResultColumns

public section

set_option doc.verso true

/-! The terms of a compound {lit}`SELECT` as resolution reads them (ADR 0019, D3): which
subqueries are the terms of a compound, the order in which SQLite finds their tables, the
column collations of the compound, and the errors of {lit}`*` that SQLite gives before it
resolves a name. -/

namespace Belay.Sqlite.Model

/-- The indexes of the terms of a compound as written, from left to right. -/
def Syntax.Compound.terms (compound : Syntax.Compound) : List Nat :=
  compound.first :: compound.rest.map (·.2)

/-- The operator and the term on the right of term {lit}`index` of a compound, or
{lean}`(none : Option (CompoundOperator × Nat))` for its right-most term and for an index that
is no term. -/
def Syntax.Compound.rightOf (compound : Syntax.Compound) (index : Nat) : Option (CompoundOperator × Nat) :=
  List.lookup index (compound.terms.zip compound.rest)

/-- The compound whose terms have the parent {lit}`parent` in the statement's list of
subqueries: {lit}`main`, the statement's compound, for {lean}`(none : Option Nat)`, else the
compound of that subquery; none when the parent is one {lit}`SELECT`. -/
def compoundOf (main : Option Syntax.Compound) (subqueries : List Syntax.Subquery) :
    Option Nat → Option Syntax.Compound
  | none => main
  | some parent => subqueries[parent]?.bind (·.compound)

/-- The subqueries under the query {lit}`node` (none for the statement's query), each before
the subqueries under it, in the order in which SQLite finds their tables
({lit}`sqlite3SelectExpand` walks each {lit}`SELECT` before the subqueries of its expressions):
in the order of the list, but the terms of a compound from the right-most term to the left-most
({lit}`pPrior`). The fuel bounds the depth; the frontend lists a subquery after the query
around it, so the depth is below the number of subqueries. -/
def scopeOrder (main : Option Syntax.Compound) (subqueries : List Syntax.Subquery) : Nat → Option Nat → List Nat
  | 0, _ => []
  | fuel + 1, node =>
    let children := (List.range subqueries.length).filter fun index => (subqueries[index]?.map (·.parent)) == some node
    let ordered := if (compoundOf main subqueries node).isSome then children.reverse else children
    ordered.flatMap fun child => child :: scopeOrder main subqueries fuel (some child)

/-- The error of SQLite's expansion of {lit}`*` and {lit}`x.*` in the result columns over the
scope of their query, which SQLite gives before it resolves a name ({lit}`selectExpander`):
{lit}`no tables specified` for {lit}`*` without {lit}`FROM`, {lit}`no such table: x` for
{lit}`x.*` when no source of the query has the name {lit}`x`. SQLite expands every column, and
the last error replaces the earlier ones. None when every column expands. -/
def starIssue (scope : Scope) (columns : List Syntax.ResultColumn) : Option ValueIssue :=
  columns.foldl (fun issue column => (match column with
    | .star => if !(scope.inner.any (·.namesVisible)) then some (.prepare .noTablesSpecified) else none
    | .sourceStar name => if (scope.starColumns? name).isSome then none else some (.prepare (.noSuchSource name))
    | .expression .. => none) <|> issue) none

/-- The collation of each result column of a term in the sense of {lit}`sqlite3ExprCollSeq`,
in the order of its outputs: a column of {lit}`*` or {lit}`x.*` has its expanded operand's collation, an
expression its explicit collation, else its column's ({name}`Syntax.Expr.columnCollation`),
else none. -/
def optionalCollations (scope : Scope) (results : List Syntax.ResultColumn) : List (Option Collation) :=
  results.flatMap fun
    | .star => scope.visible.map fun (position, column) => scope.starCollation position column
    | .sourceStar name => ((scope.starColumns? name).map (·.map fun (position, column) => scope.starCollation position column)).getD []
    | .expression value _ _ => [value.explicitCollation <|> value.columnCollation scope]

/-- The collation of each of the {lit}`width` columns of a compound, from the collations of its
terms from left to right ({name}`optionalCollations`): that of the left-most term whose column
has one, else {lit}`BINARY` ({lit}`multiSelectCollSeq`). For example, over a term without a
collation and a {lit}`NOCASE` term, the column is {lit}`NOCASE`:
{assert}`compoundCollations [[none], [some .nocase]] 1 = [.nocase]`. -/
def compoundCollations (terms : List (List (Option Collation))) (width : Nat) : List Collation :=
  (List.range width).map fun column => (terms.findSome? fun term => term.getD column none).getD .binary

/-- The expression of each result column of a term as written, in the order of its outputs:
none for each column of {lit}`*` and {lit}`x.*`. -/
def resultExpressions (scope : Scope) (results : List Syntax.ResultColumn) : List (Option Syntax.Expr) :=
  results.flatMap fun
    | .star => scope.visible.map fun _ => none
    | .sourceStar name => ((scope.starColumns? name).map (·.map fun _ => none)).getD []
    | .expression value _ _ => [some value]

/-! The {lit}`ORDER BY` of a compound {lit}`SELECT` (ADR 0019, D3; {lit}`resolveCompoundOrderBy`
of {lit}`resolve.c`). Each term names a result column: by a column number, else on each term of
the compound from the left, by an {lit}`AS` alias of that term, then as an expression equal to a
result expression of that term. The match reads the term without its outer {lit}`COLLATE`, and
the sort uses that {lit}`COLLATE`. Paths are those of {lit}`Syntax.Subquery`: the {lit}`ORDER BY`
terms are child 5. -/

/-- A term of a compound as resolution has it when it resolves the compound's {lit}`ORDER BY`:
the scope of the term, its syntax, the resolved query and its shape. -/
structure CompoundTerm where
  /-- The scope of the term, enclosed by those of the queries around the compound. -/
  scope : Scope
  /-- The term as written. -/
  written : Syntax.Subquery
  /-- The resolved term. -/
  query : Resolved.Query
  /-- The shape of the resolved term. -/
  shape : SubqueryShape
  /-- Shapes of the term's expression subqueries, needed for derived-column affinity. -/
  shapes : SubqueryShapes := {}

/-- Whether an {lit}`ORDER BY` expression that resolves to the same expression as a result
expression of a term matches it as SQLite compares them ({lit}`sqlite3ExprCompare`): both read
one column by name, or a column of {lit}`*` (none as written), or the result expression without
its outer {lit}`COLLATE` is the same as written ({name}`Syntax.Expr.same`). -/
def sameAsWritten (resolved : Resolved.Expr) (written : Option Syntax.Expr) (expression : Syntax.Expr) : Bool :=
  let named := fun (value : Syntax.Expr) => value matches .identifier .. | .qualified ..
  (resolved matches .column _) && named expression && (written.all fun value => named value.withoutCollate.1) ||
    written.any fun value => value.withoutCollate.1.same expression

/-- The result column of one term that an {lit}`ORDER BY` expression without its outer
{lit}`COLLATE` names: the first column whose {lit}`AS` alias is the name; else the first
result expression equal to the expression resolved over the term's own sources only
({name}`Scope.inner`), which needs the same expression as written ({name}`sameAsWritten`), else
{name}`RestrictionKind.compoundOrderByTerm`. An expression that does not resolve there matches
no column. An aggregate is {name}`RestrictionKind.compoundOrderByTerm`, and a name of an alias
inside an expression {name}`RestrictionKind.aliasInExpression`. The occurrences are those of the
alias use, or of the expression resolved over the term, whether or not the term matched. -/
def termMatchTraced (dqs : Bool) (term : CompoundTerm) (expression : Syntax.Expr) :
    Traced ValueIssue (Option Nat) :=
  let aliases := resultAliases term.scope term.written.columns
  let byAlias := match expression with
    | .identifier name _ => aliasIndex aliases name
    | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
    | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
    | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
    | .concatenate .. | .raise .. => none
  match byAlias with
  | some column => do
    if let .identifier name quote := expression then Traced.record (aliasUseOccurrence name quote column)
    pure (some column)
  | none =>
    if !expression.aggregateCalls.isEmpty then throw (.restriction [] .compoundOrderByTerm)
    else if namesAlias term.scope (aliases.filterMap id) expression then throw aliasInExpression
    else
      let attempt := resolveOperandTraced dqs term.scope.inner {} false expression
      let decided : Except ValueIssue (Option Nat) := match attempt.drop with
        | .error (.prepare _) => .ok none
        | .error issue@(.restriction ..) => .error issue
        | .ok (resolved, _) => match term.query.columns.findIdx? (· == .scalar resolved) with
          | none => .ok none
          | some column =>
            if sameAsWritten resolved ((resultExpressions term.scope term.written.columns).getD column none) expression
            then .ok (some column) else .error (.restriction [] .compoundOrderByTerm)
      ⟨decided, attempt.trace, attempt.log⟩

/-- The result column that an {lit}`ORDER BY` expression names on the first term from the left
where it matches one ({name}`termMatchTraced`), or none. The occurrences are those of the term
that matched, else those of the last term. -/
def firstMatchTraced (dqs : Bool) (expression : Syntax.Expr) :
    List CompoundTerm → NameTrace → Traced ValueIssue (Option Nat)
  | [], last => ⟨.ok none, last, .empty⟩
  | term :: rest, _ =>
    let attempt := termMatchTraced dqs term expression
    match attempt.drop with
    | .ok none => if rest.isEmpty then attempt else firstMatchTraced dqs expression rest attempt.trace
    | .ok (some _) | .error _ => attempt

/-- The result column that an {lit}`ORDER BY` expression names on the first term from the left
where it matches one ({name}`firstMatchTraced`), or none, without the occurrences. -/
def firstMatch (dqs : Bool) (terms : List CompoundTerm) (expression : Syntax.Expr) : Except ValueIssue (Option Nat) :=
  (firstMatchTraced dqs expression terms []).drop

/-- The collation of an outer {lit}`COLLATE` of an expression, which a compound's sort uses
after SQLite replaces the matched expression by its column number; none without one. -/
def Syntax.Expr.outerCollation (expression : Syntax.Expr) : Option Collation :=
  match expression with
  | .collate .. => expression.explicitCollation
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .qualified .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate ..
  | .raise .. => none

/-- Resolve the {lit}`ORDER BY` of a compound over its terms, with its column collations: first
each column number, out of range as SQLite's {lit}`%r ORDER BY term out of range - should be
between 1 and %d`; then every other term on each term of the compound ({name}`firstMatchTraced`), and
the first term that names no column is SQLite's
{lit}`%r ORDER BY term does not match any column in the result set`. A term sorts under its
outer {lit}`COLLATE` ({name}`Syntax.Expr.outerCollation`), else under the column's collation:
{lit}`columns` without the rewrite of SQLite, and {lit}`leftmost`, the collations of the
left-most term's expressions, when SQLite sorts the compound as {lit}`SELECT * FROM (compound)`
({lit}`derived`). An outer {lit}`COLLATE` with a name that names no collation is
{name}`RestrictionKind.unknownCollation`. The names of the terms are recorded at child 0 of the
term. -/
def resolveCompoundOrderByTraced (dqs : Bool) (terms : List CompoundTerm) (columns leftmost : List Collation)
    (derived : Bool) (orderBy : List Syntax.OrderTerm) : Traced ValueIssue (List Resolved.SortTerm) := do
  let width := columns.length
  let numbers ← Traced.mapAll (fun (term, item) => match term.expression.withoutCollate with
    | (_, false) => throw (.restriction [5, item] .unknownCollation)
    | (expression, true) => match columnNumber expression with
      | some number => if 1 ≤ number ∧ number ≤ width then pure (some (number.toNat - 1))
        else throw (.prepare (.orderByOutOfRange (item + 1) width))
      | none => pure none) orderBy.zipIdx
  let matched ← Traced.mapAll (fun ((term, number), item) => match number with
    | some column => pure (some column)
    | none => Traced.under [5, item, 0] (firstMatchTraced dqs term.expression.withoutCollate.1 terms [])) (orderBy.zip numbers).zipIdx
  let found ← Traced.mapAll (fun (column, item) => match column with
    | some column => pure column
    | none => throw (.prepare (.orderByNoMatch (item + 1)))) matched.zipIdx
  pure ((orderBy.zip found).map fun (term, column) =>
    { key := .output column, descending := term.descending,
      collation := term.expression.outerCollation.getD ((if derived then leftmost else columns).getD column .binary) })

/-- The sort terms of the {lit}`ORDER BY` of a compound: {name}`resolveCompoundOrderByTraced` without
its occurrences. -/
def resolveCompoundOrderBy (dqs : Bool) (terms : List CompoundTerm) (columns leftmost : List Collation) (derived : Bool)
    (orderBy : List Syntax.OrderTerm) : Except ValueIssue (List Resolved.SortTerm) :=
  (resolveCompoundOrderByTraced dqs terms columns leftmost derived orderBy).drop

/-! Resolution of a compound {lit}`SELECT` from its resolved terms (ADR 0019, D3): its columns,
their collations, its {lit}`ORDER BY` and its window, and its shape as a subquery. SQLite resolves
the terms from right to left and checks the number of columns of a term against the term on its
right after the names of that term; the compound's {lit}`ORDER BY` comes last. -/

/-- SQLite's error when term {lit}`index` of a compound and the term on its right have a
different number of result columns, after the names of term {lit}`index`
({lit}`SELECTs to the left and right of %s do not have the same number of result columns`, with
the operator between them): {lit}`width` is the number of columns of term {lit}`index`, and
{lit}`later` the shapes of the subqueries from {lit}`base` on. None when the numbers are the same
or the index is no term with a term on its right. -/
def compoundColumnsIssue (compound : Option Syntax.Compound) (index width base : Nat) (later : List SubqueryShape) :
    Option ValueIssue :=
  (compound.bind (·.rightOf index)).bind fun (operator, right) =>
    if (later[right - base]?.map (·.columns)) == some width then none else some (.prepare (.compoundColumns operator))

/-- The terms of a compound whose parent is {lit}`parent`, from left to right
({name}`CompoundTerm`), from the scopes and the syntax of the statement's subqueries and the
resolved queries and shapes of the subqueries from {lit}`base` on; else
{name}`RestrictionKind.subqueryHere`, which the frontend never gives. -/
def compoundTerms (base : Nat) (parent : Option Nat) (compound : Syntax.Compound) (scopes : List Scope)
    (subqueries : List Syntax.Subquery) (queries : List Resolved.Query) (shapes : List SubqueryShape) :
    Except ValueIssue (List CompoundTerm) :=
  compound.terms.mapM fun index =>
    let term : Option CompoundTerm := do
      let written ← subqueries[index]?
      if base ≤ index && written.parent == parent &&
          (shapes[index - base]?.map (·.parent)) == some parent then
        let query ← queries[index - base]?
        pure {
          scope := ← scopes[index]?
          written
          query
          shape := ← shapes[index - base]?
          shapes := { current := some index, later := shapes.drop (index + 1 - base), outer := query.outer } }
      else none
    match term with
    | some term => .ok term
    | none => .error (.restriction [] .subqueryHere)

/-- Whether SQLite sorts a compound as {lit}`SELECT * FROM (compound)`
({lit}`convertCompoundSelectToSubquery`): an operator is not {lit}`UNION ALL` and an
{lit}`ORDER BY` term has a {lit}`COLLATE`. -/
def sortsAsDerived (compound : Syntax.Compound) (orderBy : List Syntax.OrderTerm) : Bool :=
  compound.rest.any (fun (operator, _) => operator != .unionAll) && orderBy.any (·.expression.explicitCollation.isSome)

/-- Whether a compound query as written has no clause of its own besides {lit}`ORDER BY`,
{lit}`LIMIT` and {lit}`OFFSET`, as the frontend writes it. -/
def Syntax.Subquery.compoundForm (query : Syntax.Subquery) : Bool :=
  query.columns.isEmpty && query.source.isNone && query.joins.isEmpty && query.filter.isNone &&
    query.groupBy.isEmpty && query.having.isNone && !query.distinct

/-- Resolve a compound query from its resolved terms, from left to right, with {lit}`outer`
cells of the queries around it: a query without sources or columns of its own whose
{name}`Resolved.Query.compound` names the terms, with the names of the left-most term, or of
the derived table's columns ({name}`derivedNames`) when SQLite sorts it as
{lit}`SELECT * FROM (compound)` ({name}`sortsAsDerived`), the
column collations of {name}`compoundCollations`, the {lit}`ORDER BY` of
{name}`resolveCompoundOrderByTraced` and the window of a single {lit}`SELECT`; and its shape as a
subquery. The shape has the number of columns, the affinity and the collations of the first
column of the right-most term, or of the derived table when {name}`sortsAsDerived` holds.
The FLEXNUM flag follows the same selection as affinity.
The derived column has its column collation and no explicit collation; a scalar subquery
still supplies no collation to its containing expression. The declared-type origin always
follows the right-most term. The shape also has the lowest cell that a term reads.
A compound with another clause of its own, or without terms, is
{name}`RestrictionKind.subqueryHere`, which the frontend never gives. The occurrences are those of the
{lit}`ORDER BY` of the compound. -/
def resolveCompoundBodyTraced (dqs : Bool) (outer : Nat) (query : Syntax.Subquery) (compound : Syntax.Compound)
    (terms : List CompoundTerm) : Traced ValueIssue (Resolved.Query × SubqueryShape) := do
  let (some first, some last) := (terms.head?, terms.getLast?) | throw (.restriction [] .subqueryHere)
  if !query.compoundForm then throw (.restriction [] .subqueryHere)
  let width := first.query.columns.length
  let collations := compoundCollations (terms.map fun term => optionalCollations term.scope term.written.columns) width
  let derived := sortsAsDerived compound query.orderBy
  let names ← if !derived then pure first.query.names else
    match derivedNames first.scope first.written.columns first.query.names with
    | some names => pure names
    | none => throw (.restriction [5] .compoundOrderByTerm)
  let order ← resolveCompoundOrderByTraced dqs terms collations (resultCollations first.scope first.written.columns) derived
    query.orderBy
  let (limitValue, limitParameter) ← windowValue [6] query.limit
  let (offsetValue, offsetParameter) ← windowValue [7] query.offset
  if offsetValue.any (· < 0) then throw (.restriction [7] .negativeOffset)
  let resolved : Resolved.Query :=
    { sources := [], filter := none, aggregate := false, groupBy := [], columns := [], names,
      orderBy := order, offset := (offsetValue.getD 0).toNat,
      limit := limitValue.bind fun value => if value < 0 then none else some value.toNat,
      limitParameter, offsetParameter, outer,
      compound := some { first := compound.first, rest := compound.rest, collations } }
  let sourceColumns := compoundSourceColumns (terms.map fun term =>
    resultSourceColumns term.scope term.shapes term.written.columns term.query.names)
  let shape : SubqueryShape :=
    { parent := query.parent, columns := width,
      originType := last.shape.originType,
      flexibleNumeric := if derived then sourceColumns.head?.any (·.flexibleNumeric) else last.shape.flexibleNumeric,
      affinity := if derived then sourceColumns.head?.bind (·.affinity) else last.shape.affinity,
      explicitCollation := if derived then none else last.shape.explicitCollation,
      columnCollation := if derived then sourceColumns.head?.map (·.collation) else last.shape.columnCollation,
      lowest := terms.foldl (fun lowest term => minPosition lowest term.shape.lowest) none, derived }
  pure (resolved, shape)

/-- The query and the shape of a compound from its resolved terms: {name}`resolveCompoundBodyTraced`
without its occurrences. -/
def resolveCompoundBody (dqs : Bool) (outer : Nat) (query : Syntax.Subquery) (compound : Syntax.Compound)
    (terms : List CompoundTerm) : Except ValueIssue (Resolved.Query × SubqueryShape) :=
  (resolveCompoundBodyTraced dqs outer query compound terms).drop

end Belay.Sqlite.Model
