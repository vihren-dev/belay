module

import all Belay.Sqlite.Model.Resolution.Scope.ScopeOwn
import all Belay.Sqlite.Model.Resolution.Select.QueryExpressions
import Belay.Sqlite.Model.Forms.ExprAnyLaws
import all Belay.Sqlite.Model.Resolution.Select.CountStatementResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.DuplicateKeyLaws
import all Belay.Sqlite.Model.Resolution.Select.ExistsStatementResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.ScalarSubqueryResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.SubquerySelectResolutionLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveStatement
public import Belay.Sqlite.Model.Resolution.Select.DuplicateKeys
public import Belay.Sqlite.Model.Resolution.Select.GroupTermLaws
public import Belay.Sqlite.Model.Resolution.Select.SimpleSelectLaws

public section

set_option doc.verso true

/-! The resolution of {lit}`SELECT c FROM t [WHERE w] GROUP BY k HAVING count(*) > 1` (ADR 0017, S4 and S6): the body of the query
resolves to the duplicate-key query ({name}`Belay.Sqlite.Model.Resolved.Query.duplicateKeys`) of its resolved sources,
grouping key and collation. The lemma takes the resolved sources and grouping term as hypotheses, because the catalog
is free. -/

namespace Belay.Sqlite.Model

/-- For every statement {lit}`SELECT 1 WHERE NOT EXISTS (SELECT c FROM t [WHERE w] GROUP BY k HAVING count(*) > 1)` of a
table that the catalog of the state has at a position, without table-function arguments, where the result column
{lit}`c` (without alias), the condition {lit}`w` and the grouping term {lit}`k` resolve in the scope of the table as
{name}`resolveQueryBody_duplicateKeys` requires, resolution gives the simple query without source and with the
condition {lit}`NOT EXISTS` of subquery 0, and the duplicate-key query of the first source of the table as its one
subquery, and leaves the state as it is. With the literal {lit}`1` as the column and no {lit}`WHERE`, this is the
statement of S4. The source reference has no indexed query. The table reference names no schema: it is not a
{lit}`before.t` source. Proof sketch: {name}`resolveStatement_select_of_resolveSelect` and
{name}`resolveSelect_noFrom_one_subquery`; the subquery resolves by {name}`resolveQueryBody_duplicateKeys` in the scope
of its table ({name}`resolveSources_table`, {name}`resolvePendingSources_table`), and the statement's query by
{name}`resolveQueryBody_simple` in the empty scope with the shape of the subquery, as for the other forms of
{lit}`NOT EXISTS`. -/
theorem resolveStatement_selectOne_notExists_duplicateKeys (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (value : Syntax.Expr) (text : String) (filter : Option Syntax.Expr)
    (term : Syntax.Expr) (name : String) (count : normalizeIdentifier name = "count")
    (position : Nat) (table : CatalogTable) (column : Resolved.Expr) (columnName : String) (affinity : Option Affinity)
    (key : Resolved.Expr) (collation : Collation) (whereCondition : Option Resolved.Expr)
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (notCall : aggregateCall value = false) (noCalls : value.aggregateCalls = [])
    (columnResolves : resolveAll (resolveResultColumn context.profile.dqsDml (tableScope state.catalog reference position table)
      { current := some 0, aggregates := [.callStar name] }) [.expression value none text] =
      .ok [[(.scalar column, columnName, affinity)]])
    (columnGrouped : column.grouped [key] = true)
    (columnFeeds : (column.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false)
    (filterResolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) [] filter
      whereCondition { current := some 0, aggregates := [.callStar name] })
    (groupResolves : GroupTermResolvesIn context.profile.dqsDml (tableScope state.catalog reference position table)
      { current := some 0, aggregates := [.callStar name] } (.scalar column, columnName, affinity)
      (value.collationIn (tableScope state.catalog reference position table)) term key collation) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] none [] (some (.not (.exists 0))) [] []
        none none
        [Syntax.Subquery.mk [.expression value none text] (some reference) [] filter [term] [] none none none
          (some (.compare .gt (.callStar name) (.numeric "1"))) false none none] none false none) =
      .ok (.query (Resolved.Query.selectOneWhere (.not (.exists 0)))
        [Resolved.Query.duplicateKeys [Resolved.QuerySource.first position] whereCondition column columnName key collation],
        state) := by
  have simple : ∀ source filter, (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] source [] filter [] [] none none
      none none false none none).Simple := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noFeed : (([[(Resolved.Output.scalar (.literal (.integer 1)), "1", (none : Option Affinity))]] :
      List (List (Resolved.Output × String × Option Affinity))).flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false := by
    simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step]
  have ownTable : (tableScope state.catalog reference position table).ownSources =
      tableScope state.catalog reference position table := by
    simp [Scope.ownSources, tableScope, Scope.singleAt]
  have subBody := resolveQueryBody_duplicateKeys context.profile.dqsDml (tableScope state.catalog reference position table)
    (some 0) [] [] _ (some reference) value text filter term name count column columnName affinity key collation _ whereCondition
    notCall noCalls columnResolves columnGrouped columnFeeds filterResolves groupResolves ownTable
    (resolvePendingSources_table _ _ position)
  have mainResolves : ∀ shape : SubqueryShape, shape.parent = none →
      FilterResolves context.profile.dqsDml [] [] (some (.not (.exists 0))) (some (.not (.exists 0))) { later := [shape] } :=
    fun _ parentless => FilterResolves.of_term (term := .not (.exists 0)) (result := (.not (.exists 0), none))
      (by simp [namesAlias])
      (by simp [resolveOperand_not, condition, resolveOperand_exists (SubqueryShapes.find_only parentless), Bind.bind,
        Except.bind])
  have mainBody := fun shape (parentless : shape.parent = none) =>
    resolveQueryBody_simple context.profile.dqsDml [] none [shape] [] [] (Syntax.Subquery.mk [.expression (.numeric "1") none "1"]
      none [] (some (.not (.exists 0))) [] [] none none none none false none none) (simple _ _) _ (some (.not (.exists 0))) _
    (resolveColumns_one _ _ _) (by simpa [resultAliases] using mainResolves shape parentless)
    (resolvePendingSources_nil _ _) noFeed
  refine resolveStatement_select_of_resolveSelect context state
    (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] none [] (some (.not (.exists 0))) [] [] none none none none false none none)
    _ rfl rfl _ ?_
  refine resolveSelect_noFrom_one_subquery context state.catalog _ _ rfl rfl rfl (by simp [starIssue]) rfl rfl rfl _ _
    (resolveSources_table state.catalog reference position table namedSource current arguments found) (by simp [starIssue]) _ _
    (by simpa [resultAliases] using subBody) _ rfl _ _ (by simpa using mainBody _ rfl) ?_
  simp [Resolved.Query.expressions, Resolved.Query.keptExpressions, Resolved.Query.simple, Resolved.Output.scalars,
    Resolved.Output.operands, Resolved.Expr.any_step _ (.literal _),
    Resolved.Expr.any_step _ (.not _), Resolved.Expr.any_step _ (.exists _), Resolved.Expr.isFallibleCall_step]

end Belay.Sqlite.Model
