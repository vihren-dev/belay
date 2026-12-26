module

public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Query.Exec

public section

set_option doc.verso true

/-! The pieces of one statement's run that {lit}`StatementStep` combines: the unique keys of a
table, the checked write of INSERT and UPDATE, and what running a statement gives, with the run
of a write that checks foreign keys (ADR 0018, D4). -/

namespace Belay.Sqlite.Model

/-- Store a write's result when it satisfies the constraints of the given keys and its
rowids are distinct ({name}`LiteralData.rowidsDistinct`), or fail with
{lean}`ExecutionError.constraintViolation` and the input database. -/
def checkedWrite (database : Database) (target : Nat) (keys : List UniqueKey) (result : Table) : Effect :=
  if LiteralData.constraints keys result && LiteralData.rowidsDistinct result then
    .ok (database.setRows target result.rows)
  else .error (.constraintViolation, database)

/-- The outcome of INSERT: SQLite inserts the rows in order, and refuses a rowid alias
that is not an integer before the constraints of its row
({name}`LiteralData.aliasMismatch`), so the first such row is
{lean}`ExecutionError.datatypeMismatch` unless the rows before it already fail; with no
such row, {name}`checkedWrite` of the table with all rows inserted ({lit}`result`, which is
{name}`LiteralData.inserted`). A failure keeps the input database. -/
def insertOutcome (database : Database) (target : Nat) (keys : List UniqueKey) (table : Table)
    (rows : List (List Value)) (result : Table) : Effect :=
  match rows.findIdx? (LiteralData.aliasMismatch table.shape) with
  | some index =>
    let before := LiteralData.inserted table (rows.take index)
    if LiteralData.constraints keys before && LiteralData.rowidsDistinct before then
      .error (.datatypeMismatch, database)
    else .error (.constraintViolation, database)
  | none => checkedWrite database target keys result

/-- The effect of updating a table without trigger or foreign-key rules. A rowid alias that
cannot hold its assigned value gives a datatype mismatch. Otherwise {name}`checkedWrite`
checks the resulting rows and stores them on success. -/
def updateOutcome (database : Database) (target : Nat) (keys : List UniqueKey) (context : Resolved.EvalContext)
    (table : Table) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr) (result : Table) : Effect :=
  if LiteralData.updateMismatch context table assignments filter then .error (.datatypeMismatch, database)
  else checkedWrite database target keys result

/-! What a write without foreign-key checks and without trigger programs does to the counters of
its connection (ADR 0024, D2, checked natively with 3.51.0): the counts of a plain INSERT, an
INSERT with {lit}`ON CONFLICT` clauses or algorithms, an UPDATE and a DELETE, from the same
computation that gives their effect. A write that checks foreign keys or runs programs has the
counts of its row engine ({name}`Belay.Sqlite.Model.KeyRun`). -/

namespace LiteralData

/-- The rowid that {lit}`last_insert_rowid()` takes after a statement inserted the rows into a
table: the rowid of the last of them, and none for a table {lit}`WITHOUT ROWID` or when no row
was inserted, because the statement then leaves the value. -/
def lastInsertedRowid (shape : CatalogTable) (inserted : List Row) : Option Int :=
  if shape.withoutRowid then none else inserted.getLast?.map (·.rowid)

/-- Whether the first rows of an INSERT can be in the table together: the table with them keeps
the constraints of its keys and has distinct rowids, as {name}`checkedWrite` checks. -/
def prefixHolds (keys : List UniqueKey) (table : Table) (rows : List (List Value)) : Bool :=
  let result := inserted table rows
  constraints keys result && rowidsDistinct result

/-- The number of rows that a plain INSERT stores before it stops. SQLite checks each row before
it inserts it, so the rows are the longest first part of the rows that {name}`prefixHolds` accepts,
up to the first row with a rowid alias that is no integer ({name}`aliasMismatch`). A prefix that
holds makes every shorter prefix hold, so the count is the number of prefixes that hold. -/
def insertedBefore (keys : List UniqueKey) (table : Table) (rows : List (List Value)) : Nat :=
  let limit := (rows.findIdx? (aliasMismatch table.shape)).getD rows.length
  ((List.range limit).filter fun index => prefixHolds keys table (rows.take (index + 1))).length

/-- The counts of a plain INSERT of the rows (ADR 0024, D2). A success changes one row for each
row, and sets {lit}`last_insert_rowid()` to the rowid of the last. A failure of the statement
changes no row, and sets {lit}`last_insert_rowid()` to the rowid of the last row that the
statement stored before the failing row ({name}`insertedBefore`), which the rollback of the
statement does not take back. -/
def insertCounts (effect : Effect) (keys : List UniqueKey) (table : Table) (rows : List (List Value)) : Counts :=
  let stored (count : Nat) : Option Int :=
    if count = 0 then none else lastInsertedRowid table.shape ((inserted table (rows.take count)).rows.drop table.rows.length)
  match effect with
  | .ok _ => { changes := some rows.length, total := rows.length, lastRowid := stored rows.length }
  | .error _ => { changes := some 0, lastRowid := stored (insertedBefore keys table rows) }

/-- The rows that the reached rows of an INSERT with clauses or algorithms wrote, in order: the
rows that they inserted or updated. -/
def upsertWritten (steps : List UpsertStep) : List Row :=
  steps.flatMap fun step => match step.result with
    | .ok (_, written) => written.toList
    | .error _ => []

/-- The rows that the reached rows of an INSERT with clauses or algorithms inserted, in order:
the written rows that no clause handled. A {lit}`DO UPDATE` row does not set
{lit}`last_insert_rowid()`. -/
def upsertInserted (keys : List UniqueKey) (clauses : List Resolved.ConflictClause) (steps : List UpsertStep) :
    List Row :=
  steps.flatMap fun step => match step.result with
    | .ok (_, some written) =>
      if (handlingClause keys clauses step.before (proposedRow step.before step.values)).isNone then [written] else []
    | .ok (_, none) | .error _ => []

/-- The counts of an INSERT with clauses or algorithms (ADR 0024, D2): it changes each row that it
inserted or updated; a FAIL failure keeps the rows before the failing row, and every other
failure keeps none. {lit}`last_insert_rowid()` takes the rowid of the last inserted row, also
when the statement fails later. -/
def upsertCounts (keys : List UniqueKey) (clauses : List Resolved.ConflictClause) (shape : CatalogTable)
    (steps : List UpsertStep) (failure : Option ExecutionError) : Counts :=
  let kept := if failure.any (· ≠ .constraintFail) then 0 else (upsertWritten steps).length
  { changes := some kept, total := kept, lastRowid := lastInsertedRowid shape (upsertInserted keys clauses steps) }

/-- The counts of an UPDATE or a DELETE that changed the rows ({lit}`changed`, the number of rows
that its filter selects) when it succeeds: it changes each of them. A failure changes none. -/
def changedCounts (effect : Effect) (changed : Nat) : Counts :=
  match effect with
  | .ok _ => { changes := some changed, total := changed }
  | .error _ => { changes := some 0 }

end LiteralData

/-! The writes that run row by row with foreign keys (ADR 0018, D4) or triggers (D5): INSERT,
UPDATE, DELETE and DROP TABLE over {name}`Belay.Sqlite.Model.runRows`, with SQLite's end of statement: a counter of violations other than zero
fails the statement as ABORT ({lit}`sqlite3VdbeCheckFkImmediate`), also after a FAIL failure,
which then keeps nothing; a ROLLBACK failure stays one. Checked natively: a FAIL failure of a
later row after a row without a parent is {lit}`FOREIGN KEY constraint failed`. -/

/-- Whether the model describes the state of a run over the input database whose own
subqueries are none when {lit}`plain` is set ({name}`KeyRun.ready`). -/
def keyReady (input : Database) (target : Nat) (plain : Bool) (state : KeyState) : Bool :=
  ((plain && !state.subqueried) || state.acted.isEmpty) &&
    state.acted.all (fun (slot, position) =>
      let before := if slot == state.slot then some input else state.images.bind (·.get slot)
      before.any fun db => (db.table position).all fun table =>
        LiteralData.tableReady (db.catalog.uniqueKeys position table.shape) table) &&
    ((state.slot, target) :: state.acted).all fun (slot, position) =>
      (state.target input.catalog slot).any fun db =>
        (db.rowsAt position).all (LiteralData.boundedInteger ·.rowid)

/-- What a write that kept its own rows does to the counters (ADR 0024, D2): it changes the rows
that it counted, adds them and the rows of its completed nested writes to the total, and takes the
last row that it inserted. -/
def KeyState.keptCounts (state : KeyState) : Counts :=
  { changes := some state.own, total := state.own + state.credited, lastRowid := state.inserted }

/-- What a write that failed and lost its own rows does to the counters (ADR 0024, D2): it changes
no row, adds only the rows of its completed nested writes to the total, and takes the last row that
it inserted before it failed, which the rollback of the statement does not take back. -/
def KeyState.failedCounts (state : KeyState) : Counts :=
  { changes := some 0, total := state.credited, lastRowid := state.inserted }

/-- The end of a write that runs row by row over the input database, whose own subqueries are
none when {lit}`plain` is set: a counter other than zero fails as ABORT, also after a FAIL
failure; a FAIL failure keeps the rows that it reached, a ROLLBACK failure rolls them back with
the transaction, and every other error keeps the input database. The counts are those of
{name}`KeyState.keptCounts` for a success and a FAIL failure that keeps its rows, and those of
{name}`KeyState.failedCounts` for every failure that loses them. -/
def keyRun (input : Database) (target : Nat) (plain : Bool) : Except KeyStop KeyState → KeyRun
  | .error .undescribed => { effect := .error (.unmodeled, input), written := [], ready := false }
  | .error (.error reason state) =>
    { effect := .error (reason, input), written := [], counts := state.failedCounts, ready := true }
  | .error (.stopped .rollback state) =>
    { effect := .error (.constraintRollback, state.database input.catalog), written := [],
      counts := state.failedCounts, ready := keyReady input target plain state }
  | .error (.stopped .fail state) =>
    if state.counter != 0 then
      { effect := .error (.constraintViolation, input), written := [], counts := state.failedCounts,
        ready := keyReady input target plain state }
    else { effect := .error (.constraintFail, state.database input.catalog), written := state.written,
           counts := state.keptCounts, images := state.images, ready := keyReady input target plain state }
  | .ok state =>
    if state.counter != 0 then
      { effect := .error (.constraintViolation, input), written := [], counts := state.failedCounts,
        ready := keyReady input target plain state }
    else { effect := .ok (state.database input.catalog), written := state.written, counts := state.keptCounts, images := state.images,
           ready := keyReady input target plain state }

/-- The foreign-key links that a write with the rules checks: those of the catalog when the rules
check keys, none otherwise. -/
def Resolved.WriteRules.links (rules : Resolved.WriteRules) (catalog : Catalog) : List ForeignKeyLink :=
  if rules.keys then catalog.foreignKeyLinks else []

/-- The frame of a write with the rules at the clock value, with the conflict algorithm of its
{lit}`OR` clause, which its programs inherit: its programs and the setting of recursive
triggers, with nothing running. -/
def Resolved.WriteRules.frame (rules : Resolved.WriteRules) (clock : Int) (algorithm : Option ConflictAlgorithm) :
    RowFrame :=
  { clock, slot := rules.slot, keys := rules.keys, programs := rules.programs, recursive := rules.recursive, algorithm }

/-- The run of a work with the rules at the clock value ({name}`runRows`), with fuel one more
than the trigger depth limit, from the rows of the database; its programs inherit the algorithm.
The optional {lit}`failure` is an error that ends the statement after its rows, as the failure of
the query of an INSERT from a query does: when the rows all succeed, the statement stops with that
error, keeps no row, and counts only the rows that it wrote before the error. -/
def rowsKeys (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork) (database : Database)
    (plain : Bool) (algorithm : Option ConflictAlgorithm := none) (failure : Option ExecutionError := none)
    (images : Option (Schemas Database) := none) : KeyRun :=
  let frame := rules.frame clock algorithm
  let outcome := automaticWork database frame work
    (runRows database.catalog (rules.links database.catalog) (rules.depth + 1) frame work) images
  match failure, outcome with
  | some reason, .ok state =>
    { keyRun database target plain (.error (.error reason state)) with ready := keyReady database target plain state }
  | _, _ => keyRun database target plain outcome

/-- An INSERT of the rows into the table at the position with the rules: a write of several rows
when it has more than one row, a key whose algorithm is REPLACE or a trigger of INSERT on the
table, as SQLite's {lit}`isMultiWrite` is, or when its rows come from a query ({lit}`fromQuery`).
Its programs inherit the algorithm of its {lit}`OR` clause, none without one. The optional
{lit}`failure` ends the statement after the rows ({name}`rowsKeys`). -/
def insertKeys (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (rows : List (List Value)) (database : Database) (plain : Bool)
    (algorithm : Option ConflictAlgorithm := none) (fromQuery : Bool := false)
    (failure : Option ExecutionError := none)
    (images : Option (Schemas Database) := none) : KeyRun :=
  let multiWrite := fromQuery || rows.length > 1 || policy.keys.contains .replace ||
    rules.programs.any fun program => program.targetSchema == rules.slot && program.table == target && program.event == .insert
  rowsKeys rules clock target (.insert target rows policy clauses multiWrite true) database plain algorithm failure images

/-- An UPDATE with the rules: the rows that the filter selects, in scan order, each with its new
row as {name}`LiteralData.assign` and {name}`LiteralData.movedRowid` give it from the row at the
time SQLite writes it. -/
def updateKeys (context : Resolved.EvalContext) (rules : Resolved.WriteRules) (target : Nat) (table : Table)
    (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr) (database : Database) (plain : Bool)
    (images : Option (Schemas Database) := none) : KeyRun :=
  let rowids := (table.scanRows.filter (LiteralData.selected context filter)).map (·.rowid)
  let change (row : Row) := LiteralData.movedRowid table.shape.rowidAlias
    (LiteralData.assign context table.shape.columns assignments row)
  let assigned := assignments.map (·.1)
  rowsKeys rules context.clock target (.update target change assigned (table.shape.changedColumns assigned) rowids true)
    database plain (images := images)

/-- A DELETE with the rules: the rows that the filter selects, in scan order. -/
def deleteKeys (context : Resolved.EvalContext) (rules : Resolved.WriteRules) (target : Nat) (table : Table)
    (filter : Option Resolved.Expr) (database : Database) (plain : Bool)
    (images : Option (Schemas Database) := none) : KeyRun :=
  let rowids := (table.scanRows.filter (LiteralData.selected context filter)).map (·.rowid)
  rowsKeys rules context.clock target (.delete target rowids true false true) database plain (images := images)

/-- DROP TABLE of a table that foreign keys reference: SQLite first deletes every row of the
table with {lit}`disableTriggers` ({name}`oldSteps` with {lit}`ignore`), then fails when the counter
is not zero and otherwise removes the objects at the positions from the database after the
DELETE. -/
def dropKeys (rules : Resolved.WriteRules) (clock : Int) (positions : List Nat) (database : Database)
    (images : Option (Schemas Database) := none) : KeyRun :=
  match positions, positions.head?.bind database.table with
  | target :: _, some table =>
    let run := rowsKeys rules clock target (.delete target (table.scanRows.map (·.rowid)) false true false) database true (images := images)
    match run.effect with
    | .ok after => { run with effect := .ok (after.dropWithSequence positions) }
    | .error _ => run
  | _, _ => { effect := .ok (database.dropWithSequence positions), written := [], ready := true }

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
that the optimization may copy ({name}`RecordTransfer.rowids`) writes its rows under the rowids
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
    let plan := recordTransfer target cells query algorithm rules database sourceImage table
    match plan.productions query context sourceImage !collects with
    | none | some [] => { effect := .error (.unmodeled, database), ready := false }
    | some (first :: others) =>
      let run := fun production => insertSelectOutcome clock context database target table (plan.cells cells) clauses algorithm rules
        subqueries.isEmpty production images
      let main := run first
      let rest := others.map run
      { main with
        ready := main.ready && rest.all (fun other => other.ready && other.effect.isModeled) && (rules.isNone || others.isEmpty) &&
          insertSelectTransferReady plan.rowids main && Resolved.subqueriesPlain subqueries &&
          Resolved.cellsReady context [Resolved.fixedCells cells] &&
          (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning),
        alternatives := if rules.isNone then rest.map fun other => { effect := other.effect, counts := other.counts, keyRows := other.keyRows }
          else [] }

end Belay.Sqlite.Model
