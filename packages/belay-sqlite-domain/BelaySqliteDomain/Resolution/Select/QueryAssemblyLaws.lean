module

public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Context
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.Aggregates
public import BelaySqliteDomain.Resolution.Select.FunctionCalls
public import BelaySqliteDomain.Resolution.Select.Functions
public import BelaySqliteDomain.Resolution.Select.JoinUsing
public import BelaySqliteDomain.Resolution.Select.Operands
public import BelaySqliteDomain.Resolution.Select.QueryBody
public import BelaySqliteDomain.Resolution.Select.ResultColumns
public import BelaySqliteDomain.Resolution.Select.SelectResolution
public import BelaySqliteDomain.Resolution.Select.Sources
public import BelaySqliteDomain.Resolution.Select.SyntaxExpressions
public import BelaySqliteDomain.Resolution.Write.Assignments
import BelaySqliteDomain.Forms.FormLaws
import BelaySqliteDomain.Resolution.Scope.TracedLaws
import BelaySqliteDomain.Resolution.TracedAttr
import all BelaySqliteDomain.Resolution.Scope.Context
import all BelaySqliteDomain.Resolution.Scope.Traced
import all BelaySqliteDomain.Resolution.Select.Aggregates
import all BelaySqliteDomain.Resolution.Select.Operands
import all BelaySqliteDomain.Resolution.Select.QueryBody
import all BelaySqliteDomain.Resolution.Select.ResultColumns
import all BelaySqliteDomain.Resolution.Select.SelectResolution
import all BelaySqliteDomain.Resolution.Select.Sources

public section

set_option doc.verso true

/-! The equations of {lit}`resolveAggregateCall` and {lit}`resolveGroupTerm` in the shape that the
functions had before the name trace was threaded through them: proofs about the aggregates of a
query and its grouping terms unfold them with {lit}`simp only [traced_arms]` and meet the same
steps as before. -/

namespace Belay.Sqlite.Model

/-- For every scope, shapes and function name: the call with a star in place of its arguments, for
example {lit}`count(*)`, is the aggregate that counts rows. Proof
sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveAggregateCall_callStar (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (name : String) : resolveAggregateCall dqs scope shapes (.callStar name) = .ok .countRows := by rfl

/-- For every grouping term that is an unqualified name which a column of the scope has: the term
reads that column, with the collation of the term, and an issue is moved to the term. Proof sketch:
unfold the traced form; the name is found, so the lookup of the operand is the read of the column. -/
@[traced_arms] theorem resolveGroupTerm_identifier_found (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (aliases : List (Option Identifier)) (outputs : List (Resolved.Output × String × Option Affinity))
    (collations : List Collation) (item : Nat) (name : Identifier) (quote : Syntax.QuoteKind) (position : Nat)
    (reads : List Nat) (found : scope.resolveName name = .found position reads) :
    resolveGroupTerm dqs scope shapes aliases outputs collations item (.identifier name quote) =
      ((scope.nameRead reads).map fun operand => (operand.1, (Syntax.Expr.identifier name quote).collationIn scope)).mapError
        (ValueIssue.under [4, item]) := by
  simp only [resolveGroupTerm, resolveGroupTermTraced, found, identifierTraced, traced_drop]
  cases scope.nameRead reads <;> rfl

/-- For every grouping term that is a collated column ({name}`Syntax.Expr.collatedColumn`: a name
under one {lit}`COLLATE` that reads a column of the scope, or any qualified name under one
{lit}`COLLATE`, which enters operand resolution even when its lookup fails), the term resolves as
its operand does, with the collation of the term, and an issue is moved to the term. The formula
requires nothing of any other term under {lit}`COLLATE`. Proof sketch: unfold the traced form; the
hypothesis selects the operand branch. -/
theorem resolveGroupTerm_collatedColumn (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (aliases : List (Option Identifier)) (outputs : List (Resolved.Output × String × Option Affinity))
    (collations : List Collation) (item : Nat) (operand : Syntax.Expr) (name : Identifier)
    (collated : (Syntax.Expr.collate operand name).collatedColumn scope = true) :
    resolveGroupTerm dqs scope shapes aliases outputs collations item (.collate operand name) =
      ((resolveOperand dqs scope shapes true (.collate operand name)).map fun resolved =>
        (resolved.1, (Syntax.Expr.collate operand name).collationIn scope)).mapError (ValueIssue.under [4, item]) := by
  simp only [resolveGroupTerm, resolveGroupTermTraced, resolveOperand, collated, ite_true, traced_drop]
  cases (resolveOperandTraced dqs scope shapes true (operand.collate name)).drop <;> rfl

/-- For every grouping term that is not a name, not under {lit}`COLLATE` and not an integer
({name}`columnNumber`), the term resolves as an expression ({name}`resolveGroupExpressionTraced`).
For example {lit}`GROUP BY lower(a)`, {lit}`GROUP BY a+0` and {lit}`GROUP BY 1.0`. Proof sketch:
split on the form of the term; the hypotheses close the name, {lit}`COLLATE` and integer cases. -/
theorem resolveGroupTerm_expression (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (aliases : List (Option Identifier)) (outputs : List (Resolved.Output × String × Option Affinity))
    (collations : List Collation) (item : Nat) (term : Syntax.Expr)
    (notName : ∀ name quote, term ≠ .identifier name quote) (notCollate : ∀ operand name, term ≠ .collate operand name)
    (number : columnNumber term = none) :
    resolveGroupTerm dqs scope shapes aliases outputs collations item term =
      (resolveGroupExpressionTraced dqs scope shapes aliases item term).drop := by
  cases term <;> simp_all [resolveGroupTerm, resolveGroupTermTraced]

/-- For every grouping term that is an expression with no aggregate call, no subquery and no
result alias of {lit}`aliases`, the term resolves as a {lit}`WHERE` operand does
({name}`resolveOperand`), with the collation of the term, and an issue is moved to the term.
Proof sketch: the three conditions are false, so the traced form is the traced operand. -/
theorem resolveGroupExpression_operand (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (aliases : List (Option Identifier)) (item : Nat) (term : Syntax.Expr) (noAggregates : term.aggregateCalls = [])
    (noSubquery : term.hasSubquery = false) (noAlias : namesAlias scope (aliases.filterMap id) term = false) :
    (resolveGroupExpressionTraced dqs scope shapes aliases item term).drop =
      ((resolveOperand dqs scope shapes true term).map fun resolved => (resolved.1, term.collationIn scope)).mapError
        (ValueIssue.under [4, item]) := by
  simp only [resolveGroupExpressionTraced, noAggregates, noSubquery, noAlias, resolveOperand, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ite_false, traced_drop]
  cases (resolveOperandTraced dqs scope shapes true term).drop <;> rfl

/-! The equation of {lit}`resolveQueryBody` in the shape that the function had before the name trace
was threaded through it: the proofs of the laws about a query body unfold it with
{lit}`simp only [traced_arms]` and meet the same steps as before. -/

/-- For every query body: it lists the aggregate calls of the query and resolves them, then the result
columns, {lit}`WHERE`, the sources, the grouping terms, {lit}`HAVING` and the ordering terms, and
checks the clauses against each other, exactly as {name}`resolveQueryBodyTraced` does without its
trace. Proof sketch: unfold both sides to the projection of the traced steps, push the projection
through the monad with {lit}`traced_drop`, and split on the alias test of each ordering term. -/
@[traced_arms] theorem resolveQueryBody_arm (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (outerAliases : List Identifier) (pending : List PendingSource) (query : Syntax.Subquery) :
    resolveQueryBody dqs scope shapes outerAliases pending query = (do
    let aggregate := !query.groupBy.isEmpty || query.columns.any fun
      | .expression value _ _ => !value.aggregateCalls.isEmpty
      | .star | .sourceStar _ => false
    let calls := (query.columns.flatMap (fun
        | .expression value _ _ => if aggregateCall value then [] else value.aggregateCalls
        | .star | .sourceStar _ => []) ++
      (if aggregate then query.having.toList.flatMap Syntax.Expr.aggregateCalls ++
        query.orderBy.flatMap (·.expression.aggregateCalls) else [])) |> Syntax.Expr.distinctList
    let shapes := { shapes with aggregates := calls }
    let aggregates ← resolveAll (fun _ call => resolveAggregateCall dqs scope shapes call) calls
    let outputs := (← resolveAll (resolveResultColumn dqs scope shapes) query.columns).flatten
    -- SQLite resolves the result columns before it checks HAVING.
    if query.having.isSome && !aggregate then throw (.prepare .havingNonAggregate)
    let aliases := resultAliases scope query.columns
    let visibleAliases := aliases.filterMap id ++ outerAliases
    let condition ← match query.filter with
      | none => pure none
      | some term =>
        if namesAlias scope visibleAliases term then throw (aliasInExpression.under [3])
        else do pure (some (← condition [3] (resolveOperand dqs scope shapes true term)))
    -- SQLite resolves a result column alias in an ON condition as it does in WHERE.
    if let some item := aliasJoinItem? scope visibleAliases query.joins then
      throw (aliasInExpression.under [2, item, 2])
    let sources ← resolvePendingSources dqs scope pending
    let collations := resultCollations scope query.columns
    let terms ← resolveAll (resolveGroupTerm dqs scope.ownSources shapes aliases outputs collations) query.groupBy
    if aggregate && !outputs.all (groupedOutput (terms.map Prod.fst) ·.1) then
      throw (.restriction [0] .bareColumn)
    let having ← match query.having with
      | none => pure none
      | some term =>
        if namesAlias scope visibleAliases term then throw (aliasInExpression.under [9])
        else
          let resolved ← Belay.Sqlite.Model.condition [9] (resolveOperand dqs scope shapes false term)
          if resolved.grouped (terms.map Prod.fst) then pure (some resolved) else throw (.restriction [9] .bareColumn)
    let order ← resolveAll (resolveOrderTerm dqs scope.ownSources shapes aliases visibleAliases outputs collations
      (terms.map Prod.fst) aggregate query.distinct) query.orderBy
    let feedsCall := fun (expression : Resolved.Expr) =>
      expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)
    let scalars := outputs.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none
    let sorted := order.filterMap fun term => match term.key with
      | .expression expression => some expression
      | .output _ => none
    if (scalars ++ having.toList ++ sorted).any feedsCall then
      throw (.restriction [] .aggregateInExpression)
    let (limitValue, limitParameter) ← windowValue [6] query.limit
    let (offsetValue, offsetParameter) ← windowValue [7] query.offset
    if offsetValue.any (· < 0) then throw (.restriction [7] .negativeOffset)
    if windowSkipsFailure query.groupBy query.limit query.offset (outputs.map (·.1) ++ aggregates.map .aggregate) then
      throw (.restriction [6] .windowedGroupSum)
    let deciding := if aggregate then
      decidingCall scope query calls aggregates (writtenResults scope query.columns) (outputs.map (·.1)) else none
    return ({ sources, filter := condition, aggregate, groupBy := terms,
              columns := outputs.map (·.1), names := outputs.map (·.2.1), orderBy := order,
              offset := (offsetValue.getD 0).toNat,
              limit := limitValue.bind fun value => if value < 0 then none else some value.toNat,
              limitParameter, offsetParameter,
              outer := shapes.outer, aggregates, having,
              distinct := if query.distinct then some collations else none,
              deciding,
              firstRowColumns := if deciding.isSome then firstRowResults scope.ownSources query.columns query.groupBy else [] },
            (outputs.head?.bind (·.2.2)))
  ) := by
  cases hF : query.filter <;> cases hH : query.having <;>
  cases hJ : aliasJoinItem? scope ((resultAliases scope query.columns).filterMap id ++ outerAliases) query.joins <;>
  simp only [resolveQueryBody, resolveQueryBodyTraced, Syntax.Subquery.aggregateSlots, Syntax.Subquery.aggregateBlock,
    resolveAggregateCall,
    resolvePendingSources, traced_drop, hF, hH, hJ, Option.isSome_none, Option.isSome_some, Option.get_some, Bool.false_eq_true, dite_false, dite_true] <;>
  rfl

/-! The expressions checked before running a query block. -/

namespace Resolved

/-- For every query, {name}`Query.expressions` equals its filter as a list, followed by
the expressions of each source in order, followed by {name}`Query.keptExpressions`.
Proof sketch: unfold {name}`Query.expressions`. -/
theorem Query.expressions_eq (query : Query) :
    query.expressions =
      query.filter.toList ++ query.sources.flatMap QuerySource.expressions ++ query.keptExpressions := by
  rfl

/-- The expressions of {lit}`SELECT 1 WHERE c` are the condition and the literal 1. Proof sketch: the
definitions compute. -/
theorem Query.selectOneWhere_expressions (condition : Expr) :
    (Query.selectOneWhere condition).expressions = [condition, .literal (.integer 1)] := by rfl

/-- For each query, {name}`Query.keptExpressions` lists scalar columns, column
operands, aggregate operands, grouping expressions, order keys and the optional
HAVING expression, in that order. Proof sketch: unfold the concatenation. -/
theorem Query.keptExpressions_eq (query : Query) :
    query.keptExpressions =
    query.columns.flatMap Output.scalars ++ query.columns.flatMap Output.operands ++
      query.aggregates.flatMap (Output.aggregate · |>.operands) ++ query.groupBy.map Prod.fst ++
      query.orderBy.flatMap (·.key.expressions) ++ query.having.toList := by rfl

/-- Binding the limit and offset of any query preserves its expression list.
Proof sketch: both projections ignore the window fields. -/
theorem Query.expressions_window (q : Query) (limit : Option Nat) (offset : Nat) :
    ({ q with limit, offset, limitParameter := none, offsetParameter := none } : Query).expressions =
      q.expressions := by rfl

/-- A simple query has the given sources, filter, columns and names, with no grouping,
ordering, window or distinct clause. Proof sketch: unfold {name}`Query.simple`. -/
theorem Query.simple_eq (sources : List QuerySource) (filter : Option Expr) (columns : List Output)
    (names : List String) :
    Query.simple sources filter columns names =
      { sources, filter, aggregate := false, groupBy := [], columns, names, orderBy := [], offset := 0,
        limit := none, limitParameter := none, offsetParameter := none, outer := 0, aggregates := [],
        having := none, distinct := none } := by rfl

/-- For every scalar output, its only scalar is the expression itself and there
are no aggregate operands. Proof sketch: both projections compute. -/
theorem Output.scalar_parts (term : Expr) :
    (Output.scalar term).scalars = [term] ∧ (Output.scalar term).operands = [] := by
  exact ⟨rfl, rfl⟩

/-- Every first table source has an empty expression list because it has no join condition.
Proof sketch: expand the first source and compute the list. -/
theorem QuerySource.first_expressions (position : Nat) :
    (QuerySource.first position).expressions = [] := by rw [QuerySource.first_eq]; rfl

/-- Every simple query lists its filter, source expressions, scalar expressions and
aggregate operands in that order. Proof sketch: expand the query and discard empty lists. -/
theorem Query.simple_expressions (sources : List QuerySource) (filter : Option Expr)
    (columns : List Output) (names : List String) :
    (Query.simple sources filter columns names).expressions =
      filter.toList ++ sources.flatMap QuerySource.expressions ++
        (columns.flatMap Output.scalars ++ columns.flatMap Output.operands) := by
  simp [Query.expressions, Query.keptExpressions, Query.simple]

/-- Every whole-table aggregate lists the optional filter, then the source expressions,
then the operands of the aggregate. Proof sketch: expand the sole result column. -/
theorem Query.aggregateOf_expressions (sources : List QuerySource) (filter : Option Expr)
    (aggregate : Aggregate) (name : String) :
    (Query.aggregateOf sources filter aggregate name).expressions =
      filter.toList ++ sources.flatMap QuerySource.expressions ++ (Output.aggregate aggregate).operands := by
  simp [Query.expressions, Query.keptExpressions, Query.aggregateOf, Output.scalars]

/-- A table drawn from the initial state with no join condition has no source
expressions, at every position. Proof sketch: compute the source expression list. -/
theorem QuerySource.initial_expressions (position : Nat) :
    ({ kind := .inner, source := .initialTable position, condition := none } : QuerySource).expressions = [] := by
  rfl

/-- Setting any outer width preserves the expression list of every query.
Proof sketch: the list ignores that field. -/
theorem Query.expressions_outer (query : Query) (outer : Nat) :
    ({ query with outer } : Query).expressions = query.expressions := by rfl

/-- A simple projection lists the optional filter, then the source expressions, then the
projected expressions in order. Proof sketch: each scalar contributes itself and no operands. -/
theorem Query.simple_scalar_expressions (sources : List QuerySource) (filter : Option Expr)
    (columns : List Expr) (names : List String) :
    (Query.simple sources filter (columns.map Output.scalar) names).expressions =
      filter.toList ++ sources.flatMap QuerySource.expressions ++ columns := by
  simp [Query.simple_expressions, List.flatMap_map, Output.scalar_parts]

end Resolved

/-- For every sources, condition and result name, the expressions of the count query are the condition, if
any, then the expressions of the sources ({name}`Resolved.QuerySource.expressions`): {lit}`count(*)` has no
operand. Proof sketch: the definitions compute. -/
theorem Resolved.Query.countOf_expressions (sources : List Resolved.QuerySource) (condition : Option Resolved.Expr)
    (name : String) :
    (Resolved.Query.countOf sources condition name).expressions =
      condition.toList ++ sources.flatMap Resolved.QuerySource.expressions := by
  simp [Resolved.Query.expressions, Resolved.Query.keptExpressions, Resolved.Query.countOf, Resolved.Output.scalars,
    Resolved.Output.operands]

/-! The equations of {lit}`resolveResultColumn` in the shape that the function had before the name
trace was threaded through it: the proofs of the laws about result columns unfold it with
{lit}`simp only [traced_arms]` and meet the same steps as before. -/

/-- For every scope: {lit}`*` is {lit}`no tables specified` when the query has no source with visible
columns, else it gives every visible column. Proof sketch: unfold the traced form and push the
projection through the monad. -/
@[traced_arms] theorem resolveResultColumn_star (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (column : Nat) :
    resolveResultColumn dqs scope shapes column .star =
      if !(scope.inner.any (·.namesVisible)) then throw (.prepare .noTablesSpecified) else
      scope.visible.mapM fun (position, defined) =>
        (fun (operand : Operand) => (.scalar operand.1, defined.name.text, operand.2)) <$>
          scope.starOperand position defined := by
  simp only [resolveResultColumn, resolveResultColumnTraced, traced_drop]

/-- For every qualifier: {lit}`x.*` gives the columns of source {lit}`x`. Proof sketch: unfold the traced
form and push the projection through the monad. -/
@[traced_arms] theorem resolveResultColumn_sourceStar (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (column : Nat) (source : Identifier) :
    resolveResultColumn dqs scope shapes column (.sourceStar source) = (do
      let columns ← sourceStarColumns scope source
      pure (columns.map fun ((expression, affinity), name) => (.scalar expression, name, affinity))) := by
  simp only [resolveResultColumn, resolveResultColumnTraced, sourceStarColumns, traced_drop]

/-- For every expression and alias: an aggregate call is a whole result column, any other expression
a scalar with the affinity of its operand, and the name is the alias, else the defined name, else the
text. Proof sketch: unfold the traced form, push the projection through the monad, and split on the
alias, the expression and the aggregate that its name gives. -/
@[traced_arms] theorem resolveResultColumn_expression (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (column : Nat) (value : Syntax.Expr) (alias : Option Identifier) (text : String) :
    resolveResultColumn dqs scope shapes column (.expression value alias text) = (do
    let named := fun (output : Resolved.Output) (defined : Option String) (affinity : Option Affinity) =>
      (pure [(output, (alias.map (·.text)).getD (defined.getD text), affinity)] :
        Except ValueIssue (List (Resolved.Output × String × Option Affinity)))
    let outerAggregate := fun (operand : Resolved.Expr) =>
      if operand.readsUnder shapes shapes.outer then
        throw ((ValueIssue.restriction [] .outerAggregate).under [0, column, 0])
      else (pure () : Except ValueIssue Unit)
    let scalar := fun (defined : Option String) => do
      let (resolved, affinity) ← (resolveOperand dqs scope shapes false value).mapError
        (ValueIssue.under [0, column, 0])
      named (.scalar resolved) defined affinity
    match value with
    | .callStar name =>
      if normalizeIdentifier name == "count" then named (.aggregate .countRows) none none
      else throw ((starCallIssue name).under [0, column, 0])
    | .call name [] =>
      if normalizeIdentifier name == "count" then named (.aggregate .countRows) none none
      else scalar none
    | .call name [operand] => match aggregateNamed name with
      | some aggregate =>
        let (resolved, _) ← (resolveOperand dqs scope shapes true operand).mapError
          (ValueIssue.under [0, column, 0, 1, 0])
        outerAggregate resolved
        if (aggregate resolved).writesJson && resolved.subtypeUndescribed then
          throw ((ValueIssue.restriction [] .jsonSubtype).under [0, column, 0, 1, 0])
        named (.aggregate ((aggregate resolved).withCollation (operand.collationIn scope))) none none
      | none => scalar none
    | .call name [first, second] => match pairAggregateNamed name with
      | some aggregate =>
        let (label, _) ← (resolveOperand dqs scope shapes true first).mapError
          (ValueIssue.under [0, column, 0, 1, 0])
        let (operand, _) ← (resolveOperand dqs scope shapes true second).mapError
          (ValueIssue.under [0, column, 0, 1, 1])
        outerAggregate (.coalesce label operand)
        if operand.subtypeUndescribed then
          throw ((ValueIssue.restriction [] .jsonSubtype).under [0, column, 0, 1, 1])
        named (.aggregate (aggregate label operand)) none none
      | none => scalar none
    | .call _ (_ :: _ :: _ :: _) | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _
    | .identifier .. | .qualified .. | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _
    | .isNull .. | .arithmetic .. | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList ..
    | .between .. | .caseOf .. | .concatenate .. | .raise .. => scalar (definedName scope value)) := by
  simp only [resolveResultColumn, resolveResultColumnTraced, resolveOperand,
    traced_drop]
  cases alias <;> cases value with
  | call name arguments =>
    rcases arguments with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩
    · simp [traced_drop]
    · cases named : aggregateNamed name <;> simp [named, traced_drop]
    · cases named : pairAggregateNamed name <;> simp [named, traced_drop]
    · simp [traced_drop]
  | _ => simp [traced_drop]

/-! The query body resolver projects the result of the traced computation. -/

/-- For every input: the projection of the traced query body is {name}`resolveQueryBody`. A proof that
meets the projection inside a traced resolver rewrites it with this equation. Proof sketch: both sides
are equal by definition. -/
theorem resolveQueryBodyTraced_drop (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (outerAliases : List Identifier) (pending : List PendingSource) (query : Syntax.Subquery) :
    (resolveQueryBodyTraced dqs scope shapes outerAliases pending query).drop =
      resolveQueryBody dqs scope shapes outerAliases pending query := by rfl

/-- For every successful query block the last visit records the input scope,
written query and returned query with exactly {name}`Syntax.Subquery.aggregateSlots`. This includes
the grouping and representative decisions in the returned query.
Proof sketch: expose the aggregate slots passed to the successful visit rule. -/
theorem resolveQueryBodyTraced_last (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (aliases : List Identifier) (pending : List PendingSource) (query : Syntax.Subquery)
    (bound : Resolved.Query × Option Affinity)
    (ok : (resolveQueryBodyTraced dqs scope shapes aliases pending query).drop = .ok bound) :
    (resolveQueryBodyTraced dqs scope shapes aliases pending query).log.toList.getLast? =
      some ⟨[], .block scope query query.aggregateSlots bound.1⟩ := by
  unfold resolveQueryBodyTraced at ok ⊢
  exact Traced.last_retain _ _ _ ok

/-! A failed read of a view during preparation leaves the catalog unchanged. -/

/-- For every completed write to a view that resolves, either the write itself resolved to that
result, or the result is a prepare error that leaves the catalog as it was (the read of the
view failed). Proof sketch: the completion changes only the one branch of a view-modify error,
and there it gives the same result or the prepare error of a failed read. -/
theorem resolveViewTarget_cases {context : ResolveContext} {catalog after : Catalog} {view : Identifier}
    {written : StatementResolution} {statement : Resolved.Statement}
    (ok : resolveViewTarget context catalog view written = .ok (statement, after)) :
    written = .ok (statement, after) ∨ (after = catalog ∧ ∃ error, statement = .prepareError error) := by
  unfold resolveViewTarget at ok
  split at ok
  · cases ok
  · rename_i written' after'
    split at ok
    · cases read : viewColumns context catalog view with
      | ok columns =>
        rw [read] at ok
        cases ok
        left
        rfl
      | error issue =>
        rw [read] at ok
        right
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError] at ok
          cases ok
          exact ⟨rfl, _, rfl⟩
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict] at ok
          · cases ok
            exact ⟨rfl, _, rfl⟩
          · cases ok
    · cases ok
      left
      rfl

end Belay.Sqlite.Model
