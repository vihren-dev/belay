module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SourceLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws

public section

set_option doc.verso true

/-! Results and termination of a simple EXCEPT query. -/

namespace Belay.Sqlite.Model.Resolved

/-- The shape of the compound subquery {lit}`q1 EXCEPT q2`: it has no source and no expression, no ordering and no
window, no cell of an outer query, and the compound of the term {lit}`first` and the one operator {lit}`EXCEPT` with the term
{lit}`later`, under the collations. -/
structure Query.PlainExcept (query : Query) (first later : Nat) (collations : List Collation) : Prop where
  /-- The query has no source. -/
  sources : query.sources = []
  /-- The query reads no cell of an outer query. -/
  outer : query.outer = 0
  /-- The query has no {lit}`ORDER BY`. -/
  orderBy : query.orderBy = []
  /-- The query skips no row. -/
  offset : query.offset = 0
  /-- The query has no {lit}`LIMIT`. -/
  limit : query.limit = none
  /-- The query has no {lit}`LIMIT ?`. -/
  limitParameter : query.limitParameter = none
  /-- The query has no {lit}`OFFSET ?`. -/
  offsetParameter : query.offsetParameter = none
  /-- The query has no expression of its own: the expressions are those of the terms. -/
  expressions : query.expressions = []
  /-- The query is the compound of the two terms. -/
  compound : query.compound = some { first, rest := [(.except, later)], collations }

/-- For every query of the shape {name}`Query.PlainExcept` and every context, the one result over the one row with
no cells is {lit}`EXCEPT` of the rows of the two terms ({name}`CompoundOperator.combine`). Proof sketch: no
{lit}`ORDER BY` sorts nothing ({name}`stableSort_of_total`), the window takes all records, and the records of a
compound are its rows. -/
theorem Query.PlainExcept.results {query : Query} {first later : Nat} {collations : List Collation}
    (shape : query.PlainExcept first later collations) (context : EvalContext) :
    query.results context [[]] = CompoundOperator.except.combine collations (context.subqueries first []).rows
      (context.subqueries later []).rows := by
  unfold Query.results
  dsimp only
  rw [stableSort_of_total _ (by simp [shape.orderBy, compareSort])]
  simp [Query.uniqueRecords, shape.compound, shape.orderBy, shape.limit, shape.offset, Query.compoundRecords,
    Query.compoundRecord, Compound.combined, combinedRows, CompoundChoices.foldl,
    compoundOperators, CompoundChoices.sample, Function.comp_def]

/-- For every query of the shape {name}`Query.PlainExcept` and every context in which both terms end done, the
compound ends done. Proof sketch: the left term runs into a table and ends done, the right term ends done, and
no {lit}`UNION ALL` term follows. -/
theorem Query.PlainExcept.ending {query : Query} {first later : Nat} {collations : List Collation}
    (shape : query.PlainExcept first later collations) (context : EvalContext)
    (leftDone : (context.subqueries first []).ending = .done) (rightDone : (context.subqueries later []).ending = .done) :
    Compound.ending context query { first, rest := [(.except, later)], collations } [] = .done := by
  have bind : query.bindWindow context.parameters = some query :=
    Query.bindWindow_literal _ query shape.limitParameter shape.offsetParameter
  simp [Compound.ending, bind, shape.orderBy, shape.offset, shape.limit, chainEnd, stepEnd, fillSteps, directTerms,
    leftDone, rightDone, RunEnd.intoTable]

/-! The run of the subqueries of {lit}`SELECT … FROM before.t WHERE p EXCEPT SELECT … FROM t` as a subquery of a
statement (ADR 0017, S6). The compound subquery has no source and two terms, which are the subqueries 1 and 2 of
the statement. Each term is a simple query of one table; the first reads the table of the initial database. The
module gives the source rows of the two kinds of term, the run of a simple subquery over the optional initial
database, and the rows and the fault of the compound: when the terms end without a failure and the rows of the
first term are identical where they compare equal, the rows are the first term without the rows that equal a row
of the second, and there is no fault. -/

/-- For every context, database, optional initial database, query whose only source is the table at a position as
an inner join without a condition, and database with that table, the source rows are the rows of the table in scan
order, with the width of the table and no fault, whatever the initial database is. Proof sketch: unfold the join of
the one source. -/
theorem Query.source_first_from (context : EvalContext) (query : Query) (database : Database) (initial : Option Database)
    (position : Nat) (table : Table) (sources : query.sources = [QuerySource.first position])
    (present : database.table position = some table) :
    query.source context database initial =
      some { rows := sourceRows table, width := table.shape.columns.length, fault := .none } := by
  simp [Query.source, sources, List.foldlM, QuerySource.join, QuerySource.first_eq, QuerySource.joinTable, joinRows,
    joinRow, joinMatches, QuerySource.matches, bind, Option.bind, pure, present]

/-- For every context, database, initial database, query whose only source is the table at a position of the
initial database as an inner join without a condition, and initial database with that table, the source rows are
the rows of that table in scan order, with the width of the table and no fault, whatever the current database is.
Proof sketch: unfold the join of the one source. -/
theorem Query.source_initialTable (context : EvalContext) (query : Query) (database initial : Database)
    (position : Nat) (table : Table)
    (sources : query.sources = [{ kind := .inner, source := .initialTable position, condition := none }])
    (present : initial.table position = some table) :
    query.source context database (some initial) =
      some { rows := sourceRows table, width := table.shape.columns.length, fault := .none } := by
  simp [Query.source, sources, List.foldlM, QuerySource.join, QuerySource.joinTable, joinRows, joinRow,
    joinMatches, QuerySource.matches, bind, Option.bind, pure, present]

/-- For every context, database, optional initial database and query without sources, the source is the one row
with no cells and no fault. Proof sketch: the fold over no source returns its start. -/
theorem Query.source_noFrom_from (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (none_ : query.sources = []) :
    query.source context database initial = some { rows := [[]], width := 0, fault := .none } := by
  simp only [Query.source, none_, List.foldlM]
  rfl

/-- For every query of the shape {name}`Query.PlainExcept`, context, database and optional initial database in which
both terms end done and the rows of the first term are identical where they compare equal
({name}`equalRowsIdentical`): the run of the query as a subquery has as rows the distinct rows of the first term that
equal no row of the second term ({name}`CompoundOperator.combine`), and it has no fault. In plain words: a compound that SQLite runs without failure and
whose kept rows do not depend on the plan has exactly the rows of the model. Proof sketch: {name}`Query.PlainExcept.results`
for the rows; the compound ends done ({name}`Query.PlainExcept.ending`), and the rows are certain because the first
term is identical, so the fault is none. -/
theorem Query.PlainExcept.subqueryRun {query : Query} {first later : Nat} {collations : List Collation}
    (shape : query.PlainExcept first later collations) (context : EvalContext) (database : Database)
    (initial : Option Database)
    (leftDone : (context.subqueries first []).ending = .done) (rightDone : (context.subqueries later []).ending = .done)
    (identical : equalRowsIdentical collations (context.subqueries first []).rows = true) :
    (query.subqueryRun context database [] initial).rows = CompoundOperator.except.combine collations
      (context.subqueries first []).rows (context.subqueries later []).rows ∧
    (query.subqueryRun context database [] initial).fault = .none := by
  have after : query.sourceAfter context [] database initial =
      some { rows := [[]], width := 0, fault := .none, outer := [] } := by
    simp [Query.sourceAfter, outerCells, shape.sources, shape.outer]
  have bind : query.bindWindow context.parameters = some query :=
    Query.bindWindow_literal _ query shape.limitParameter shape.offsetParameter
  unfold Query.subqueryRun
  rw [after]
  simp only [bind]
  rw [Query.settledRun_of_settled (by simp [Query.distinctSettled, shape.compound])]
  unfold Query.run Query.compoundRun
  simp only [shape.compound, bind, Option.map_some]
  have ended := shape.ending context leftDone rightDone
  simp only [List.headD_cons, ended]
  refine ⟨?_, ?_⟩
  · simpa using shape.results context
  · simp [Compound.combined, combinedRows, CompoundChoices.foldl,
      CompoundOperator.keepsCertain, identical, Fault.none_join, Fault.soften_none]

end Belay.Sqlite.Model.Resolved
