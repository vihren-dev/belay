module

public import BelaySqliteDomain.Write.Operations

public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Query.Exec

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-! The run of INSERT from a query (ADR 0019, D4, amended 2026-10-25). The query gives a production
({lit}`SourceProduction`): the rows that it hands to the INSERT and the failure that
ends them. The INSERT writes the rows as INSERT with {lit}`VALUES` does ({lit}`LiteralData.upsertSteps`),
one at a time, so an earlier conflict stops the statement before a later source failure, and a source
failure after rows that all succeed stops it after their writes, which a statement error rolls back:
it keeps no row (checked natively with 3.51.0, also with {lit}`OR FAIL`), counts none as changed, and
leaves {lit}`last_insert_rowid()` at the last row inserted. Each order in which SQLite may read the
query is one admitted execution; the first is the model's own run. -/

/-- The run of INSERT from a query for one production ({name}`SourceProduction`) over the table: the
rows are written as {name}`Resolved.Statement.upsert` writes its rows, and a failure of the production
after rows that all succeed ends the statement with that error and the input database. -/
def insertSelectOutcome (clock : Int) (context : Resolved.EvalContext) (database : Database) (target : Nat) (table : Table)
    (cells : List Resolved.SourceCell) (clauses : List Resolved.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (rules : Option Resolved.WriteRules) (plain : Bool) (production : SourceProduction)
    (images : Option (Schemas Database) := none) : StatementRun :=
  let keys := database.keys target table
  let policy := database.catalog.writePolicy target table.shape algorithm
  let values := insertSelectRows context table.shape.columns cells production.rows
  let steps := LiteralData.insertStream context keys policy clauses table values
  let summary := LiteralData.upsertSummary table steps
  let sourceFailure := production.failure.map SourceFailure.toError
  let failure := match summary with
    | .ok _ => sourceFailure
    | .error (reason, _, _) => some reason
  let effect : Effect := match summary with
    | .ok (result, _) => match sourceFailure with
      | none => .ok (database.setRows target result.rows)
      | some reason => .error (reason, database)
    | .error (reason, reached, _) => .error (reason, database.setRows target reached.rows)
  let run := StatementRun.withKeys effect
    (LiteralData.upsertReady keys table clauses values steps)
    (LiteralData.upsertCounts keys clauses table.shape steps failure)
    (rules.map fun rules => insertKeys rules clock target policy clauses values database plain algorithm true sourceFailure images)
  { run with keyRows := run.keyRows <|> some (LiteralData.upsertWritten steps) }

/-- Whether the run of the first production agrees with SQLite's transfer optimization: a statement
that the optimization may copy ({name}`insertSelectTransferRowids`) writes its rows under the rowids
that the model assigns one after the other. When a run does not, the model has no description of the
statement, and its run is not ready. -/
def insertSelectTransferReady (rowids : Option (List Int)) (main : StatementRun) : Bool :=
  match rowids, main.effect with
  | none, _ => true
  | some _, .error _ => false
  | some source, .ok _ => (main.keyRows.getD []).map (·.rowid) == source

/-- The run of INSERT from a query on a database (ADR 0019, D4): the run of its first production
as the statement's own run, and, for a statement without rules, the run of each other production as
an alternative execution, each with its own effect, counts and written rows. The run is ready when
every execution is, no further execution is an error with the reason {name}`ExecutionError.unmodeled`
({name}`Effect.isModeled`: such an execution has no output and would end the run), the query is plain
(also the terms of a compound: the laws of the statement read the query as an upsert), and the statement has no cell, clause or {lit}`RETURNING` expression that can
fail. A statement for which the model has no production is not ready, and neither is one that SQLite
may copy under rowids that the model does not assign ({name}`insertSelectTransferReady`). A statement
with rules (a trigger or an enforced foreign key) is described for one production only: with more
than one it is not ready, and its run has no alternative. -/
def insertSelectRun (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (cells : List Resolved.SourceCell) (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (rules : Option Resolved.WriteRules) (database : Database)
    (sourceImage : Database := database) (images : Option (Schemas Database) := none) : StatementRun :=
  match database.table target with
  | none => { effect := .error (.unmodeled, database), ready := true }
  | some table =>
    let context := Resolved.statementContext clock counters parameters sourceImage subqueries
    let collects := Resolved.Statement.collectsSource target query subqueries returning rules
    match query.productions context sourceImage !collects with
    | none | some [] => { effect := .error (.unmodeled, database), ready := false }
    | some (first :: others) =>
      let run := fun production => insertSelectOutcome clock context database target table cells clauses algorithm rules
        subqueries.isEmpty production images
      let main := run first
      let rest := others.map run
      { main with
        ready := main.ready && rest.all (fun other => other.ready && other.effect.isModeled) && (rules.isNone || others.isEmpty) &&
          insertSelectTransferReady (insertSelectTransferRowids target cells query table database rules sourceImage) main && Resolved.subqueriesPlain subqueries &&
          Resolved.cellsReady context [Resolved.fixedCells cells] &&
          upsertJsonReady clauses returning,
        alternatives := if rules.isNone then rest.map fun other => { effect := other.effect, counts := other.counts, keyRows := other.keyRows }
          else [] }

end Belay.Sqlite.Model
