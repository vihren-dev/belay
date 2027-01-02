module

public import BelaySqliteDomain.Write.Source

public import Belay.Sqlite.Model.Query.RowOrder
public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.NestedQuery

public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-! The rows that the query of an INSERT produces and the failure that ends them (ADR 0019, D4,
amended 2026-10-25; task {lit}`20261024-table-rebuild`). SQLite runs an independent query as a
coroutine that the INSERT pulls from, so a row is written before the next row is read. A query that
reads the written table, an INSERT trigger and {lit}`RETURNING` make SQLite collect the whole query
in a temporary table first ({lit}`useTempTable` of {lit}`sqlite3Insert`). So a source failure after
some rows either follows their writes or happens before any write.

The model describes the orders that it can state. A query with a total {lit}`ORDER BY` has one
order. A query of one table without {lit}`ORDER BY` has the orders of
{name}`Belay.Sqlite.Model.Table.accessOrders`. For ties, the window can select different rows
even when only one row reaches the consumer. -/

namespace Resolved

/-- Enumerate complete successful outputs of a bound block over stable
source rows. Use only after checking faults and choices upstream of sorting.
The window chooses the surviving members of each tie before the consumer
orders them. The stable sample comes first. For example, LIMIT 1 on a tie
can yield any one member. Allowing all tie orders avoids a planner model
but can prevent a proof that a particular index yields a unique answer. -/
def Query.visibleOrders (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  (query.results context rows :: (query.possibleResults context rows).flatMap fun rank =>
    groupOrders (List.map (Bags.Bag.sample rowOrder) rank)).eraseDups

/-- On a grouped query without explicit ordering, prefer the traversal
of a grouping sorter. Check membership so this heuristic cannot change
the set of visible orders. Use the stable sample for other queries. -/
def Query.preferredOrders (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  query.preferredOrdersUsing context rows (query.visibleOrders context rows)

/-- For an input with unspecified order, require a settled block without
order-dependent failures. LIMIT zero needs no rows. A window type mismatch
occurs before delivery. Only a source-free statement can otherwise report
its sampled failure here. Compound order, unresolved upstream choices and
an exhausted enumeration budget limit this listing. They do not establish
a SQL failure or absence of a particular answer. -/
def Query.windowProductions (context : EvalContext) (query : Query) (source : SourceRows)
    (streaming : Bool) : Option (List SourceProduction) :=
  query.windowProductionsUsing context source streaming fun bound =>
    bound.preferredOrders context source.rows

/-- Resolve the source once and evaluate each candidate order independently.
An outer absence means the source cannot be listed. An absent entry marks
a gap for just that order. A modeled SQL failure is a present production. -/
def Query.productionAttempts (context : EvalContext) (query : Query) (database : Database)
    (streaming : Bool) : Option (List (Option SourceProduction)) :=
  query.productionAttemptsUsing context database streaming fun source =>
    query.windowProductions context source streaming

/-- The complete listing for proofs that need coverage of every order.
When an entry is missing, use {name}`Query.productionAttempts` for the
available witnesses. Identical complete productions need only one replay. -/
def Query.productions (context : EvalContext) (query : Query) (database : Database)
    (streaming : Bool) : Option (List SourceProduction) := do
  let attempts ← query.productionAttempts context database streaming
  return (← attempts.mapM id).eraseDups

end Resolved
end Belay.Sqlite.Model
