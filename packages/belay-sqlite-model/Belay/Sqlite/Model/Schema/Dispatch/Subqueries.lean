import Belay.Sqlite.Model.Query.Eval.SettledRun
import Belay.Sqlite.Model.Schema.Dispatch.QueryFunctions
import Belay.Sqlite.Model.Query.Eval.Subqueries

set_option doc.verso true

/-! The subqueries of a statement (ADR 0018, D1): the run of one subquery for an outer row,
and the evaluation context of a statement whose expressions name its subqueries by index.
A subquery's row is the outer row followed by the subquery's own cells, so its sources are
joined after the outer row, and a correlated reference is a cell position. -/

namespace Belay.Sqlite.Model.Resolved

/-- Keep the first enclosing cells up to the given width. Pad a short row with NULL.
For example, use width zero for a top-level source. -/
def outerCells (outer : Nat) (outerRow : List Value) : List Value :=
  outerRow.take outer ++ List.replicate (outer - outerRow.length) .null

/-- The source rows of a subquery for an outer row: its sources joined in written order
({name}`QuerySource.join`) from the outer row, so each row starts with the outer cells; none
when a table is missing. An outer row with fewer cells than {name}`Query.outer`, such as the
row without cells over which the model evaluates a constant term, is filled with NULL, so the
subquery's own cells keep their positions. Excess cells are discarded at {name}`Query.outer`,
so the supplied row cannot shift the query's own cells. With no outer cells this is {name}`Query.source`. -/
def Query.sourceAfter (context : EvalContext) (outer : List Value) (query : Query) (database : Database)
    (initial : Option Database := none) : Option SourceRows :=
  let cells := outerCells query.outer outer
  query.sources.foldlM (QuerySource.join context database initial)
    { rows := [cells], width := cells.length, fault := .none, outer := cells }

/-- The run of a subquery for an outer row: the rows of {name}`Query.settledRun` over its source
rows ({name}`Query.sourceAfter`), with the fault of the sources and of the run softened to
{lean}`Fault.may`, because SQLite evaluates a subquery only when it needs its value. The fault
reads the {lit}`DISTINCT` test of the result rows (the settled run without {lit}`readsOrder`),
which {lit}`EXISTS` reads; the flags of the readers that see the order of the kept records also
read the test of the records ({name}`Query.distinctRecordsCertain`): the first row of a scalar
subquery, the rows of {lit}`IN` when the window has {lit}`LIMIT` or {lit}`OFFSET`, and the rows of
a derived source. With {lit}`LIMIT 0` the window keeps no record, so no reader sees one. A missing
table, an integer overflow and a value of its window that is not an integer
({name}`Query.bindWindow`), which the model does not describe inside a subquery, are
{lean}`Fault.may` too; the window is bound to the values of the context when the subquery
runs. Its first row is certain when the window of one row is ({name}`Query.windowCertain`),
and its first-column multiset when its own window is. Its complete rows are certain when that
window compares every output cell. Its end ({name}`RunEnd`) keeps the failure of the run
without the softening, for a compound that reads it for its terms. -/
def Query.subqueryRun (context : EvalContext) (database : Database) (outer : List Value) (query : Query)
    (initial : Option Database := none) : SubqueryRun :=
  match query.sourceAfter context outer database initial with
  | none => { rows := [], fault := .may, ending := .may }
  | some source => match query.bindWindow context.parameters with
    | none => { rows := [], fault := .may, ending := .mismatch }
    | some bound =>
      let run := bound.settledRun context source.rows (readsOrder := false)
      let kept := bound.limit == some 0 || bound.distinctRecordsCertain context source.rows
      { rows := run.rows, fault := if run.overflow then .may else (source.fault.join run.fault).soften,
        firstCertain :=
          bound.windowCertain context source.rows (some (min 1 (bound.limit.getD 1))) && kept,
        rowsCertain := bound.windowCertain context source.rows bound.limit &&
          (kept || bound.limit.isNone && bound.offset == 0),
        sourceCertain := bound.windowCertain context source.rows bound.limit true && kept,
        ending := if run.mismatch then .mismatch else if run.overflow then .overflow !bound.groupBy.isEmpty
          else match source.fault.join run.fault with
            | .none => .done
            | .may => .may
            | .must => .function }

/-- The context of a statement's subqueries at a nesting depth, with the statement's clock value,
the counters of its connection and the values bound to its parameters at every depth: with no depth left, the plain context
with the values; else subquery {lit}`index` runs ({name}`Query.subqueryRun`) in the context one
depth below, which serves the subqueries that its own expressions name, all later in the list. Every depth
reads the sources of the initial origin from the same optional {lit}`initial` database of a two-state
observation; use none outside one. -/
def subqueryContext (clock : Int) (counters : Counters) (parameters : List Value) (database : Database) (subqueries : List Query)
    (initial : Option Database := none) : Nat → EvalContext
  | 0 => { EvalContext.plain clock with parameters, counters }
  | depth + 1 =>
    { clock, parameters, counters, subqueries := fun index outer => match subqueries[index]? with
        | some query => query.subqueryRun (subqueryContext clock counters parameters database subqueries initial depth) database outer
            initial
        | none => { rows := [], fault := .none } }

/-- The evaluation context of a statement at a clock value, with the counters of its connection
and the values bound to its parameters, over a database and the optional initial database of a two-state observation:
its subqueries at the depth of their number
({name}`subqueryContext`), which bounds their nesting because each subquery's expressions name
only later ones. Without subqueries it is the plain context with the counters and the values. Use {lean}`([] : List Value)` for
the values of a statement that binds none, such as a trigger body. -/
def statementContext (clock : Int) (counters : Counters) (parameters : List Value) (database : Database) (subqueries : List Query)
    (initial : Option Database := none) : EvalContext :=
  subqueryContext clock counters parameters database subqueries initial subqueries.length

/-- For every clock value, counters, list of values, database and optional initial database, the context of a
statement without subqueries is the plain context of the clock value with the counters and the values as its
parameters, whatever the initial database. Proof
sketch: an empty list gives depth 0, and {name}`subqueryContext` at depth 0 is that context by
definition. -/
@[simp] theorem statementContext_nil (clock : Int) (counters : Counters) (parameters : List Value) (database : Database)
    (initial : Option Database) :
    statementContext clock counters parameters database [] initial =
      { EvalContext.plain clock with parameters, counters } := rfl

end Belay.Sqlite.Model.Resolved

namespace Belay.Sqlite.Model

/-- A query over a database at a clock value, with the connection counters that it reads and the
values bound to the parameters and the
subqueries of its statement: its source rows ({name}`Resolved.Query.source`) and its run over them
({name}`Resolved.Query.run`),
both in the statement's context ({name}`Resolved.statementContext`); none when a table is
missing. The optional {lit}`initial` database is the one that the sources of the initial origin read
in a
two-state observation; use none otherwise. -/
def Resolved.Query.runOn (query : Resolved.Query) (clock : Int) (counters : Counters) (parameters :
    List Value) (database : Database)
    (subqueries : List Resolved.Query) (initial : Option Database := none) : Option
      (Resolved.SourceRows × Resolved.QueryRun) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  (query.source context database initial).map fun source => (source, query.run context source.rows)

end Belay.Sqlite.Model
