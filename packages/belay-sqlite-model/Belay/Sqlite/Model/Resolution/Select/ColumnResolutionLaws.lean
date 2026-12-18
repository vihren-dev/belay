module

public import Belay.Sqlite.Model.Forms.FormLaws
public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.ResultColumns
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
public import Belay.Sqlite.Model.Resolution.Select.Subqueries
public import Belay.Sqlite.Model.Resolution.Write.Assignments
import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Select.Aggregates
import all Belay.Sqlite.Model.Resolution.Select.DerivedColumns
import all Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.ResultColumns
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import all Belay.Sqlite.Model.Resolution.Select.Subqueries

public section

set_option doc.verso true

/-! A single named result column resolves to the position of its source column. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every dialect setting, subquery shapes, table position, table name, columns, rowid flag, alias
flag, identifier that names a column of the table, quote kind, alias and text: a found identifier as the
only result column resolves to its column position. Its output name and affinity are whatever the
resolver gives. The result is the same whether the source has an alias or not ({lit}`aliased`), because
the flag only tells a name trace whether the table was written with an alias. Proof sketch: unfold the
result-column resolver for an expression that is a name, then apply the single-source name law. -/
theorem resolveColumns_identifier_at (dqs : Bool) (shapes : SubqueryShapes) (position : Option Nat)
    (tableName : Identifier) (columns : List CatalogColumn) (rowid aliased : Bool) {id : Identifier}
    (quote : Syntax.QuoteKind) {idPosition : Nat} (found : columnPosition columns id = some idPosition)
    (alias : Option Identifier) (text : String) :
    ∃ (name : String) (affinity : Option Affinity),
      resolveAll (resolveResultColumn dqs (Scope.singleAt position tableName columns rowid aliased) shapes)
        [.expression (.identifier id quote) alias text] = .ok [[(.scalar (.column idPosition), name, affinity)]] := by
  simp [resolveAll, resolveAllFrom, resolveResultColumn_expression, resolveOperand_identifier_singleAt found, Bind.bind,
    Except.bind, Pure.pure, Except.pure, Except.mapError]

/-! Resolve a scalar projection other than a call. -/

/-- Whether an expression is a function call, {lit}`f(*)` or {lit}`f(x, ...)`. The result column of an aggregate
function is no scalar, so the operand-based convenience laws exclude calls; the column-resolution
primitive also covers scalar calls. -/
def Syntax.Expr.isCall : Syntax.Expr → Bool
  | .callStar _ | .call .. => true
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified ..
  | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate ..
  | .raise .. => false

/-- A result column that is an expression other than a function call, without an alias, resolves in any scope to
the scalar column of the resolved expression, named by the defined name of the expression or else by its text,
with the affinity of the expression, when the expression resolves as an operand that is no condition. Proof
sketch: unfold {name}`resolveResultColumn`; every other form of expression takes the last branch. -/
theorem resolveColumns_scalar (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (value : Syntax.Expr) (text : String)
    (expression : Resolved.Expr) (affinity : Option Affinity) (notCall : value.isCall = false)
    (operand : resolveOperand dqs scope shapes false value = .ok (expression, affinity)) :
    resolveAll (resolveResultColumn dqs scope shapes) [.expression value none text] =
      .ok [[(.scalar expression, (definedName scope value).getD text, affinity)]] := by
  cases value <;> simp_all [Syntax.Expr.isCall, resolveAll, resolveAllFrom, resolveResultColumn_expression, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.mapError]

/-! A scalar subquery preserves the origin and collation of its result. -/

/-- The shape of a subquery with one result column that no query surrounds and that is no compound: its
affinity, the explicit collation and the column collation of its result column, and the lowest cell position
{lit}`lowest` that it reads. Supply the declaration of its origin column through
{lit}`originType`; omit it for an expression without a column origin. The
optional FLEXNUM flag defaults to false for a physical table's expression. -/
def scalarShape (affinity : Option Affinity) (explicitCollation columnCollation : Option Collation)
    (lowest : Option Nat) (originType : Option String := none) (flexibleNumeric : Bool := false) : SubqueryShape :=
  { parent := none, columns := 1, affinity, originType, flexibleNumeric,
    explicitCollation, columnCollation, lowest, derived := false }

/-- For every catalog, table reference, position, table, name and quote kind, if the table has a column of that name at
a position, the column collation of the name in the scope of the table ({name}`Syntax.Expr.columnCollation`) is the collation of the
column at that position. The formula requires nothing of a name that the table does not have. Proof sketch:
the name resolves to the column alone ({name}`resolveName_one_source`), and the scope of the table has the columns
of the table ({name}`Scope.columns_single`). -/
theorem Syntax.Expr.columnCollation_identifier_table {catalog : Catalog} {reference : Syntax.TableReference}
    {position : Nat} {table : CatalogTable} {name : Identifier} {quote : Syntax.QuoteKind} {index : Nat}
    (found : columnPosition table.columns name = some index) :
    (Syntax.Expr.identifier name quote).columnCollation (tableScope catalog reference position table) =
      table.columns[index]?.map (·.collation) := by
  simp [Syntax.Expr.columnCollation, tableScope, resolveName_one_source_at found, Scope.columns_singleAt]

/-- For a name that selects a column of a physical table, its origin type is
that column's declaration. Proof sketch: name resolution selects one cell of
the ordinary table scope, whose columns are the table's columns. -/
theorem Syntax.Expr.originType_identifier_table {catalog : Catalog} {reference : Syntax.TableReference}
    {position : Nat} {table : CatalogTable} {name : Identifier} {quote : Syntax.QuoteKind} {index : Nat}
    (found : columnPosition table.columns name = some index) (shapes : SubqueryShapes) :
    (Syntax.Expr.identifier name quote).originType (tableScope catalog reference position table) shapes =
      table.columns[index]?.bind (·.declaredType) := by
  simp only [Syntax.Expr.originType, tableScope, resolveName_one_source_at found]
  simp [Scope.nameOriginType, Scope.originTypeAt, Scope.columns, Scope.triggerCell, Scope.singleAt]

/-- For every scope, shapes, subquery syntax with one expression column and no parent, and resolved query with one column,
the shape that resolution records for the subquery is the shape of a one-column subquery ({name}`scalarShape`) with the
affinity given, the collations of the expression ({name}`firstCollations`), its
declared-type origin, FLEXNUM flag, and some lowest position. Proof sketch:
the subquery has no parent and one resolved column, and the lowest position is a fold that the lemma leaves open. -/
theorem subqueryShape_scalar (scope : Scope) (shapes : SubqueryShapes) (value : Syntax.Expr) (alias : Option Identifier)
    (text : String) (source : Option Syntax.TableReference) (filter : Option Syntax.Expr) (query : Resolved.Query)
    (affinity : Option Affinity) (one : query.columns.length = 1) :
    ∃ lowest, subqueryShape scope shapes (Syntax.Subquery.mk [.expression value alias text] source [] filter [] [] none none
      none none false none none) query affinity =
        scalarShape affinity value.explicitCollation (value.columnCollation scope) lowest
          (value.originType scope shapes) (value.flexibleNumeric scope shapes) :=
  by simp [subqueryShape, firstCollations, one, scalarShape, resultOriginTypes, resultFlexibleNumerics]

/-! A physical table has ordinary affinity metadata. -/

/-- In the scope of one physical table read from the catalog, every name resolution has ordinary
affinity metadata. Proof sketch: split on the name resolution and simplify the metadata of the single-table scope. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem Scope.nameFlexibleNumeric_singleAt (position : Option Nat) (name : Identifier)
    (columns : List CatalogColumn) (hasRowid aliased : Bool) (resolution : NameResolution) :
    (Scope.singleAt position name columns hasRowid aliased).nameFlexibleNumeric resolution = false := by
  unfold Scope.nameFlexibleNumeric
  split <;> simp [Scope.flexibleNumericAt, Scope.singleAt]

/-- Every expression in a physical table scope read from the catalog, with no resolved subqueries,
has ordinary affinity metadata. Proof sketch: follow the recursion on the expression and apply {name}`Scope.nameFlexibleNumeric_singleAt` to column names. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem Syntax.Expr.flexibleNumeric_singleAt (position : Option Nat) (name : Identifier)
    (columns : List CatalogColumn) (hasRowid aliased : Bool) (current : Option Nat) (value : Syntax.Expr) :
    value.flexibleNumeric (Scope.singleAt position name columns hasRowid aliased) { current } = false := by
  fun_induction Syntax.Expr.flexibleNumeric (Scope.singleAt position name columns hasRowid aliased) { current } value <;>
    simp_all [Scope.nameFlexibleNumeric_singleAt,
      SubqueryShapes.find, SubqueryShapes.base]

/-! The resolution of {lit}`SELECT 1 FROM t WHERE p` (ADR 0017, S4), the query form of "some row
satisfies {lit}`p`": for a table that the catalog has, the statement resolves to the simple query
of the first source of that table, the integer literal one, and the condition that {lit}`p`
resolves to in the scope of the table. A statement without {lit}`WHERE` has no condition. -/

/-- For every statement {lit}`SELECT 1 FROM t WHERE p` (or without {lit}`WHERE`) of a table that the
catalog of the state has at a position, without table-function arguments, whose condition resolves
in the scope of the table to a condition ({name}`FilterResolves`), resolution gives the simple query
of the first source of the table, the literal one named {lit}`"1"`, and that condition, with no
subquery, and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_select_simple` with
the source of {name}`resolveSources_table`, the pending source of
{name}`resolvePendingSources_table` and the column of {name}`resolveColumns_one`; the only column
is not a star and calls no aggregate. -/
theorem resolveStatement_select_one_from (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (filter : Option Syntax.Expr) (position : Nat) (table : CatalogTable)
    (condition : Option Resolved.Expr) (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (resolves : FilterResolves context.profile.dqsDml
      (tableScope state.catalog reference position table) [] filter condition) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] (some reference) [] filter [] [] none
        none [] none false none) =
      .ok (.query (Resolved.Query.simple [Resolved.QuerySource.first position] condition
        [.scalar (.literal (.integer 1))] ["1"]) [], state) := by
  have columns := resolveColumns_one context.profile.dqsDml (tableScope state.catalog reference position table) { later := [] }
  have simple : (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] filter [] [] none none none
      none false none none).Simple :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have result := resolveStatement_select_simple context state
    (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] filter [] [] none none none none false none none)
    simple rfl _ _ _ condition _ (resolveSources_table state.catalog reference position table namedSource current arguments found)
    (by simp [starIssue]) columns (by simpa [resultAliases] using resolves)
    (resolvePendingSources_table context.profile.dqsDml _ position)
    (by simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step])
  simpa using result

/-! Resolution of a one-table {lit}`SELECT` that returns one named column (ADR 0017, S6). In the scope
of one physical table, a found identifier as the only result column resolves to its column position.
With a resolving filter, the whole statement resolves to the simple query of the table at its catalog
position, returning that column. -/

/-- For every resolution context and state, table reference that names a table without a schema, query or
arguments, catalog position, table, written result columns, resolved columns and resolved condition: if the
catalog finds the table at the position, no result column calls an aggregate, no result column is a star with an issue ({name}`starIssue`), the
result columns resolve to {lit}`resolved` in the scope of the table, the written filter resolves to the
condition there with the aliases of the result columns ({name}`FilterResolves`), and no fallible call reads
an aggregate value, then the one-table {lit}`SELECT` of the columns with that filter resolves to the simple
query of the table at its catalog position, with the resolved outputs and their names in order, no
subquery and an unchanged state. The table reference names no schema: it is not a {lit}`before.t` source.
Proof sketch: {name}`resolveStatement_select_simple` with the table source of
{name}`resolveSources_table`. -/
theorem resolveStatement_select_table (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (filter : Option Syntax.Expr) (position : Nat) (table : CatalogTable)
    (condition : Option Resolved.Expr) (columns : List Syntax.ResultColumn)
    (resolved : List (List (Resolved.Output × String × Option Affinity)))
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (noAggregate : (columns.all fun
      | .expression value _ _ => value.aggregateCalls.isEmpty
      | .star | .sourceStar _ => true) = true)
    (noStar : starIssue (tableScope state.catalog reference position table) columns = none)
    (columnsOk : resolveAll (resolveResultColumn context.profile.dqsDml (tableScope state.catalog reference position table)
      { later := [] }) columns = .ok resolved)
    (resolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table)
      ((resultAliases (tableScope state.catalog reference position table) columns).filterMap id) filter condition)
    (noFeed : (resolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveStatement context state (.select columns (some reference) [] filter [] [] none none [] none false none) =
      .ok (.query (Resolved.Query.simple [Resolved.QuerySource.first position] condition
        (resolved.flatten.map (·.1)) (resolved.flatten.map (·.2.1))) [], state) :=
  resolveStatement_select_simple context state
    (Syntax.Subquery.mk columns (some reference) [] filter [] [] none none none none false none none)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, noAggregate⟩ rfl _ _ _ condition _
    (resolveSources_table state.catalog reference position table namedSource current arguments found)
    noStar columnsOk resolves (resolvePendingSources_table context.profile.dqsDml _ position) noFeed

/-- For every resolution context and state, table reference that names a table without a schema, query or
arguments, catalog position, table, resolved condition, name of a returned column and result text: if the
catalog finds the table at the position, the table has the column, and the written filter resolves to the
condition in the scope of the table ({name}`FilterResolves`), then the one-table {lit}`SELECT` of the
column with that filter resolves to the simple query of the table at its catalog position, returning
that column, with no subquery and an unchanged state. The output name is whatever the resolver names it.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch:
{name}`resolveStatement_select_table` with the one resolved column of
{name}`resolveColumns_identifier_at`. -/
theorem resolveStatement_select_column (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (filter : Option Syntax.Expr) (position : Nat) (table : CatalogTable)
    (condition : Option Resolved.Expr) (idName : Identifier) (text : String) {idPosition : Nat}
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (idFound : columnPosition table.columns idName = some idPosition)
    (resolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) []
      filter condition) :
    ∃ names, resolveStatement context state (.select [.expression (.identifier idName .none) none text]
        (some reference) [] filter [] [] none none [] none false none) =
      .ok (.query (Resolved.Query.simple [Resolved.QuerySource.first position] condition
        [.scalar (.column idPosition)] names) [], state) := by
  obtain ⟨name, affinity, columns⟩ := resolveColumns_identifier_at context.profile.dqsDml { later := [] } (some position)
    (reference.alias.getD ((state.catalog[position]?.map (·.name)).getD reference.table)) table.columns
    (!table.withoutRowid) reference.alias.isSome .none idFound none text
  refine ⟨[name], ?_⟩
  simpa using resolveStatement_select_table context state reference filter position table condition _ _ namedSource
    current arguments found rfl (by simp [starIssue]) columns (by simpa [resultAliases] using resolves)
    (by simp [Resolved.Expr.any_step _ (.column _), Resolved.Expr.isFallibleCall_step])

/-! The resolution of {lit}`SELECT e` and {lit}`SELECT e WHERE c` without {lit}`FROM` (ADR 0017, S4), the query
form of a value that needs no table. A scalar result column, including a scalar function call,
resolves to the simple query without source. The non-call convenience law derives that column
from operand resolution. -/

/-- For every no-FROM SELECT with no aggregate calls whose result column resolves to one
scalar expression and whose filter resolves, resolution gives the simple query and leaves the
state unchanged, provided no fallible call consumes an aggregate value. Scalar calls are
permitted. Proof sketch: specialize {name}`resolveStatement_select_simple` to the empty scope. -/
theorem resolveStatement_selectNoFrom_columns (context : ResolveContext) (state : ResolveState)
    (value : Syntax.Expr) (text name : String) (filter : Option Syntax.Expr)
    (expression : Resolved.Expr) (affinity : Option Affinity) (condition : Option Resolved.Expr)
    (noAggregate : value.aggregateCalls.isEmpty = true)
    (columns : resolveAll (resolveResultColumn context.profile.dqsDml [] { later := [] })
      [.expression value none text] = .ok [[(.scalar expression, name, affinity)]])
    (noFeed : expression.any (fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false)
    (resolves : FilterResolves context.profile.dqsDml [] [] filter condition) :
    resolveStatement context state (.select [.expression value none text] none [] filter [] [] none none [] none false none) =
      .ok (.query (Resolved.Query.simple [] condition [.scalar expression] [name]) [], state) := by
  have simple : (Syntax.Subquery.mk [.expression value none text] none [] filter [] [] none none none none false none none).Simple :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using noAggregate⟩
  have result := resolveStatement_select_simple context state
    (Syntax.Subquery.mk [.expression value none text] none [] filter [] [] none none none none false none none)
    simple rfl [] [] _ condition [] (resolveSources_none state.catalog) (by simp [starIssue]) columns
    (by simpa [resultAliases] using resolves) (resolvePendingSources_nil _ _) (by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil,
        List.any_cons, List.any_nil, Bool.or_false]
      apply Eq.trans _ noFeed
      congr 1)
  simpa using result

/-- For every statement {lit}`SELECT e` (or {lit}`SELECT e WHERE c`) without {lit}`FROM`, where {lit}`e` is no
function call and has no aggregate call inside, and resolves in the empty scope to an expression without a fallible call, and the condition resolves in
the empty scope to a condition ({name}`FilterResolves`), resolution gives the simple query without source, with that
condition and the one scalar column of the expression, and leaves the state as it is. Proof sketch:
{name}`resolveStatement_select_simple` with the empty source of {name}`resolveSources_none`, the column of
{name}`resolveColumns_scalar`, and no aggregate value below a fallible call ({name}`Resolved.Expr.any_and_eq_false`). -/
theorem resolveStatement_selectNoFrom (context : ResolveContext) (state : ResolveState) (value : Syntax.Expr)
    (text : String) (filter : Option Syntax.Expr) (expression : Resolved.Expr) (affinity : Option Affinity)
    (condition : Option Resolved.Expr) (notCall : value.isCall = false)
    (noAggregate : value.aggregateCalls.isEmpty = true)
    (operand : resolveOperand context.profile.dqsDml [] { later := [] } false value = .ok (expression, affinity))
    (plain : expression.any Resolved.Expr.isFallibleCall = false)
    (resolves : FilterResolves context.profile.dqsDml [] [] filter condition) :
    resolveStatement context state (.select [.expression value none text] none [] filter [] [] none none [] none false none) =
      .ok (.query (Resolved.Query.simple [] condition [.scalar expression] [(definedName [] value).getD text]) [], state) := by
  exact resolveStatement_selectNoFrom_columns context state value text _ filter expression affinity condition
    noAggregate (resolveColumns_scalar context.profile.dqsDml [] { later := [] } value text expression affinity notCall operand)
    (Resolved.Expr.any_and_eq_false _ _ expression plain) resolves

end Belay.Sqlite.Model
