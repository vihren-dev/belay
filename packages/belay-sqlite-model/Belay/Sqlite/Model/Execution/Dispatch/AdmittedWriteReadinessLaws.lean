module

public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Mutation.Exec
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedRowLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.InsertProductionLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineStepLaws
import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! What the support check of a plain write gives (ADR 0022, D3, slice 4). The statement theorems
of "rows in range", "rows wide", "rows stored" and "rows aliased" assume that the run of the
statement is ready ({lit}`StatementRun.ready`). For INSERT, UPDATE and an upsert without rules, the
run is ready only when the check of the data domain of the write passes ({lit}`LiteralData.insertReady`,
{lit}`LiteralData.updateReady` and {lit}`LiteralData.upsertReady`). These lemmas read that check
from the run. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every read image, clock value, counters, parameter list, plain INSERT and database, and every table at the
target: if the run of {name}`runStatement` is ready, the check {name}`LiteralData.insertReady` passes for
the table, the supplied cells and the table with the rows inserted. Proof sketch: without rules the
support check of the run is a conjunction that starts with this check. -/
theorem runStatement_insert_ready {clock : Int} {counters : Counters} {parameters : List Value} {target : Nat}
    {rows : List (List Resolved.Cell)} {returning : List (Resolved.Expr × String)} {subqueries : List Resolved.Query}
    {database : Database} {table : Table}
    (ready : (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).ready = true)
    (found : database.table target = some table) :
    LiteralData.insertReady (database.keys target table) table
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns rows)
      (LiteralData.inserted table (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries)
        table.shape.columns rows)) = true := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, found, Bool.and_eq_true] at ready
  exact ready.1.1.1

/-- For every read image, clock value, counters, parameter list, plain UPDATE and database, and every table at the
target: if the run of {name}`runStatement` is ready, the check {name}`LiteralData.updateReady` passes for
the table, the assignments and the updated table. The statement does not depend on
{name}`LiteralData.updateMismatch`. Proof sketch: without rules the support check of the run is a
conjunction that starts with this check. -/
theorem runStatement_update_ready {clock : Int} {counters : Counters} {parameters : List Value} {target : Nat}
    {assignments : List (Nat × Resolved.Expr)} {filter : Option Resolved.Expr}
    {returning : List (Resolved.Expr × String)} {subqueries : List Resolved.Query}
    {database : Database} {table : Table}
    (ready : (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).ready = true) (found : database.table target = some table) :
    LiteralData.updateReady (database.keys target table) table assignments
      (LiteralData.updated (Resolved.statementContext clock counters parameters sourceImage subqueries) table assignments
        filter) = true := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, found, Bool.and_eq_true] at ready
  exact ready.1.1.1

/-- For every read image, clock value, counters, parameter list, upsert without rules and database, and every table at
the target: if the run of {name}`runStatement` is ready, the check {name}`LiteralData.upsertReady` passes for
the table, the clauses, the supplied cells and the reached rows ({name}`LiteralData.upsertSteps`).
Proof sketch: without rules the support check of the run is a conjunction that starts with this
check. -/
theorem runStatement_upsert_ready {clock : Int} {counters : Counters} {parameters : List Value} {target : Nat}
    {rows : List (List Resolved.Cell)} {clauses : List Resolved.ConflictClause}
    {returning : List (Resolved.Expr × String)} {algorithm : Option ConflictAlgorithm}
    {subqueries : List Resolved.Query} {database : Database} {table : Table}
    (ready : (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database none sourceImage).ready = true) (found : database.table target = some table) :
    LiteralData.upsertReady (database.keys target table) table clauses
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns rows)
      (LiteralData.upsertSteps (Resolved.statementContext clock counters parameters sourceImage subqueries)
        (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses table
        (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns rows))
      = true := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, found, Bool.and_eq_true] at ready
  exact ready.1.1.1

/-! Constraint-checked row writes preserve arbitrary table properties. -/

/-- For every atom, database, position, table, keys and result table: if every table of the database
has the atom, the database has the table at the position, the result has the entry of the table, and the
result has the atom when it passed {name}`LiteralData.constraints` and {name}`LiteralData.rowidsDistinct`,
then the effect of {name}`checkedWrite` satisfies "every table has the atom" ({name}`Effect.Satisfies`):
the database of a success and that of an error with {name}`ExecutionError.constraintFail` have it, and any
other error requires nothing. Proof sketch: a stored result passed the check, and
{name}`Database.EachTable.setRows` stores its rows; a failure keeps the database. -/
theorem checkedWrite_satisfies {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    {target : Nat} {table : Table} (found : database.table target = some table) (keys : List UniqueKey)
    (result : Table) (shape : result.shape = table.shape)
    (holds : (LiteralData.constraints keys result && LiteralData.rowidsDistinct result) = true → atom result) :
    (checkedWrite database target keys result).Satisfies fun after => after.EachTable atom := by
  unfold checkedWrite
  split
  · rename_i passed
    have whole : ({ table with rows := result.rows } : Table) = result := by cases result; simp_all
    exact Effect.satisfies_of_effectDatabase (every.setRows found (whole ▸ holds passed))
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, database, position, table, keys, supplied rows and result table: if every table of
the database has the atom, the database has the table at the position, the result has the entry of the
table, and the result has the atom when it passed the check of {name}`checkedWrite`, then the effect of
{name}`insertOutcome` satisfies "every table has the atom" ({name}`Effect.Satisfies`). Proof sketch: a
refused rowid alias fails with the input database, and every other case is
{name}`checkedWrite_satisfies`. -/
theorem insertOutcome_satisfies {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    {target : Nat} {table : Table} (found : database.table target = some table) (keys : List UniqueKey)
    (rows : List (List Value)) (result : Table) (shape : result.shape = table.shape)
    (holds : (LiteralData.constraints keys result && LiteralData.rowidsDistinct result) = true → atom result) :
    (insertOutcome database target keys table rows result).Satisfies fun after => after.EachTable atom := by
  unfold insertOutcome
  split
  · dsimp only
    split <;> exact Effect.satisfies_of_database every rfl
  · exact checkedWrite_satisfies every found keys result shape holds

/-- For every read image, atom, clock value, counters, parameter list, plain INSERT (no foreign key rules and no
trigger programs: {lean}`(none : Option Resolved.WriteRules)`) and database: if every table of the database
has the atom, and the table of the database at the target with the rows inserted has the atom when it
passed the check of {name}`checkedWrite` (the supplied cells are {name}`Resolved.rowsAt` the statement),
then the effect of {name}`runStatement` satisfies "every table has the atom" ({name}`Effect.Satisfies`).
Proof sketch: a missing table fails with the input database, and otherwise the effect is
{name}`insertOutcome_satisfies` with {name}`LiteralData.inserted_shape`. -/
theorem runStatement_insert_atom {atom : Table → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom)
    (holds : ∀ table, database.table target = some table →
      (LiteralData.constraints (database.keys target table) (LiteralData.inserted table
          (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries)
            table.shape.columns rows)) &&
        LiteralData.rowidsDistinct (LiteralData.inserted table
          (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries)
            table.shape.columns rows))) = true →
      atom (LiteralData.inserted table (Resolved.rowsAt
        (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns rows))) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact Effect.satisfies_of_database every rfl
  · rename_i table found
    exact insertOutcome_satisfies every found _ _ _ (LiteralData.inserted_shape _ _) (holds table found)

/-- For every read image, atom, clock value, counters, parameter list, plain UPDATE and database: if every table of
the database has the atom, and, for the table at the target, the updated table has the atom when no
selected row has a refused rowid alias ({name}`LiteralData.updateMismatch`) and the table passed the check of
{name}`checkedWrite`, then the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`). Proof sketch: a missing table and a refused rowid alias fail with the input
database, and otherwise the effect is {name}`checkedWrite_satisfies`; UPDATE keeps the entry. -/
theorem runStatement_update_atom {atom : Table → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (every : database.EachTable atom)
    (holds : ∀ table, database.table target = some table →
      LiteralData.updateMismatch (Resolved.statementContext clock counters parameters sourceImage subqueries) table
        assignments filter = false →
      (LiteralData.constraints (database.keys target table) (LiteralData.updated
          (Resolved.statementContext clock counters parameters sourceImage subqueries) table assignments filter) &&
        LiteralData.rowidsDistinct (LiteralData.updated
          (Resolved.statementContext clock counters parameters sourceImage subqueries) table assignments filter)) = true →
      atom (LiteralData.updated (Resolved.statementContext clock counters parameters sourceImage subqueries) table
        assignments filter)) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, updateOutcome, Option.map_none, StatementRun.withKeys]
  split
  · exact Effect.satisfies_of_database every rfl
  · rename_i table found
    split
    · exact Effect.satisfies_of_database every rfl
    · rename_i accepted
      exact checkedWrite_satisfies every found _ _ (LiteralData.updated_shape _ _ _ _) (holds table found (by simpa using accepted))

/-- For every read image, atom that is a {name}`TableAtom`, clock value, counters, parameter list, plain DELETE and
database: if every table of the database has the atom, the effect of {name}`runStatement` satisfies
"every table has the atom" ({name}`Effect.Satisfies`). Proof sketch: DELETE stores a filter of the rows
({name}`LiteralData.deleted`), a sublist of the rows with the same entry. -/
theorem runStatement_delete_tableAtom {atom : Table → Prop} (tableAtom : TableAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.delete target filter returning subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact Effect.satisfies_of_database every rfl
  · rename_i table found
    refine Effect.satisfies_of_effectDatabase (every.setRows found ?_)
    exact tableAtom.sublist table _ ((Database.EveryTable_iff _ _).mp every _ table found) rfl (LiteralData.deleted_rows_sublist _ table _)

/-- For every property of databases with the laws of {name}`WriteLaws`, rules, clock value, target, work,
database, flag and algorithm: if the database has the property, the effect of {name}`rowsKeys` satisfies it
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have the property, and any other error requires nothing. Proof
sketch: {name}`rowsKeys_holds` for the database of the effect. -/
theorem rowsKeys_satisfies {invariant : Database → Prop} (laws : WriteLaws invariant) (rules : Resolved.WriteRules)
    (clock : Int) (target : Nat) (work : RowWork) {database : Database} (holds : invariant database) (plain : Bool)
    (algorithm : Option ConflictAlgorithm) :
    (rowsKeys rules clock target work database plain algorithm).effect.Satisfies invariant :=
  Effect.satisfies_of_effectDatabase (rowsKeys_holds laws rules clock target work holds plain algorithm)

/-! The plain INSERT and the five table atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4). A
plain INSERT has no foreign key rules and no trigger programs. Each theorem says: if the atom holds in
the database, the effect of {lit}`runStatement` keeps it, on success and on an error with
{lit}`ExecutionError.constraintFail`. "Rowids distinct" needs nothing more, because the write checks the
rowids. The other four atoms assume that the run is ready ({lit}`StatementRun.ready`): the data check
of the INSERT ({lit}`LiteralData.insertReady`) then gives the width, the stored form and the range of
the new rows. A statement that is not ready can break "rowids in range", "rows wide" and "rows stored". "Rows aliased" also needs a valid catalog, which says that
the column of a rowid alias is not generated. {lit}`AdmittedAtomsCounterExamples` has an INSERT that breaks each of these atoms. -/

/-- For every read image, clock value, counters, parameter list, target, rows of cells, returning list and subqueries,
and every database whose rowids are distinct: the effect of a plain INSERT satisfies "rowids distinct"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have distinct rowids in every table. Any other error requires
nothing. The statement does not need to be ready. Proof sketch: the write stores a table only after
the check {name}`LiteralData.rowidsDistinct` ({name}`runStatement_insert_atom`). -/
theorem runStatement_insert_rowidsDistinct (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (distinct : database.RowidsDistinct) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      Database.RowidsDistinct :=
  runStatement_insert_atom (atom := Table.RowidsDistinct) clock counters parameters target rows returning
    subqueries distinct fun _ _ passed => passed_rowidsDistinct passed

/-- For every read image, clock value, counters, parameter list, target, rows of cells, returning list and subqueries,
and every database whose rowids are in range: if the run of a plain INSERT is ready, the effect satisfies
"rowids in range" ({name}`Effect.Satisfies`). Any error other than
{name}`ExecutionError.constraintFail` requires nothing. Proof sketch: the data check of the INSERT
contains {name}`Table.RowidsInRange` of the table after the INSERT ({name}`insertReady_parts`). -/
theorem runStatement_insert_rowidsInRange (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (inRange : database.RowidsInRange)
    (ready : (runStatement clock counters parameters (.insert target rows returning subqueries none)
      database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      Database.RowidsInRange :=
  runStatement_insert_atom (atom := Table.RowidsInRange) clock counters parameters target rows returning
    subqueries inRange fun _ found _ => (insertReady_parts (runStatement_insert_ready ready found)).2.2.2

/-- For every read image, clock value, counters, parameter list, target, rows of cells, returning list and subqueries,
and every database whose rows are wide: if the run of a plain INSERT is ready, the effect satisfies
"rows wide" ({name}`Effect.Satisfies`): every row has one cell for each column. Any error other than
{name}`ExecutionError.constraintFail` requires nothing. Proof sketch: the data check of the INSERT
says that each supplied row has the width ({name}`insertReady_parts`), and a new row has the width of
its supplied row ({name}`LiteralData.inserted_wide`). -/
theorem runStatement_insert_rowsWide (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (wide : database.RowsWide)
    (ready : (runStatement clock counters parameters (.insert target rows returning subqueries none)
      database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      Database.RowsWide :=
  runStatement_insert_atom (atom := Table.RowsWide) clock counters parameters target rows returning
    subqueries wide fun _ found _ => LiteralData.inserted_wide ((Database.EveryTable_iff _ _).mp ((Database.RowsWide_iff _).mp wide) _ _ found)
      (insertReady_parts (runStatement_insert_ready ready found)).2.1

/-- For every read image, clock value, counters, parameter list, target, rows of cells, returning list and subqueries,
and every database whose rows are stored: if the run of a plain INSERT is ready, the effect satisfies
"rows stored" ({name}`Effect.Satisfies`): every cell is in the stored form of its column. Any error
other than {name}`ExecutionError.constraintFail` requires nothing. Proof sketch: the data check of the
INSERT says that the table passes {name}`LiteralData.aliasReady` and each supplied row is stored
({name}`insertReady_parts`); then {name}`LiteralData.inserted_stored`. -/
theorem runStatement_insert_rowsStored (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (stored : database.RowsStored)
    (ready : (runStatement clock counters parameters (.insert target rows returning subqueries none)
      database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      Database.RowsStored :=
  runStatement_insert_atom (atom := Table.RowsStored) clock counters parameters target rows returning
    subqueries stored fun _ found _ =>
      let parts := insertReady_parts (runStatement_insert_ready ready found)
      LiteralData.inserted_stored ((Database.EveryTable_iff _ _).mp ((Database.RowsStored_iff _).mp stored) _ _ found) parts.1 parts.2.2.1

/-- For every read image, limits, clock value, counters, parameter list, target, rows of cells, returning list and
subqueries, and every database whose rows are aliased and whose catalog is valid under the limits: if the
run of a plain INSERT is ready, the effect satisfies "rows aliased" ({name}`Effect.Satisfies`): the
alias cell of every row is the integer rowid. Any error other than {name}`ExecutionError.constraintFail`
requires nothing. Proof sketch: a valid catalog does not generate the alias column
({name}`Database.aliasUngenerated`), each supplied row has the width ({name}`insertReady_parts`), and
{name}`LiteralData.inserted_aliased` gives the new rows. -/
theorem runStatement_insert_rowsAliased (limits : Limits) (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (aliased : database.RowsAliased) (valid : database.catalog.Valid limits)
    (ready : (runStatement clock counters parameters (.insert target rows returning subqueries none)
      database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      Database.RowsAliased :=
  runStatement_insert_atom (atom := Table.RowsAliased) clock counters parameters target rows returning
    subqueries aliased fun _ found _ => LiteralData.inserted_aliased ((Database.EveryTable_iff _ _).mp ((Database.RowsAliased_iff _).mp aliased) _ _ found)
      (Database.aliasUngenerated valid found) (insertReady_parts (runStatement_insert_ready ready found)).2.1

/-! The plain UPDATE and the five table atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4). A
plain UPDATE has no foreign key rules and no trigger programs. Each theorem says: if the atom holds in
the database, the effect of {lit}`runStatement` keeps it, on success and on an error with
{lit}`ExecutionError.constraintFail`. "Rowids distinct" needs nothing more, because the write checks the
rowids. "Rows wide" and "rows stored" need nothing more either: an UPDATE keeps the width, and it
stores each new cell. "Rows aliased" needs a valid catalog, which says that the column of a rowid alias
is not generated; an UPDATE that would set the alias to a value that is not an integer fails before it
writes ({lit}`LiteralData.updateMismatch`). "Rowids in range" assumes that the run is ready
({lit}`StatementRun.ready`), because an UPDATE can move a row to a rowid out of range. -/

/-- For every read image, clock value, counters, parameter list, target, assignments, filter, returning list and
subqueries, and every database whose rowids are distinct: the effect of a plain UPDATE satisfies "rowids
distinct" ({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have distinct rowids in every table. Any other error requires
nothing. The statement does not need to be ready. Proof sketch: the write stores a table only after
the check {name}`LiteralData.rowidsDistinct` ({name}`runStatement_update_atom`). -/
theorem runStatement_update_rowidsDistinct (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (distinct : database.RowidsDistinct) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).effect.Satisfies Database.RowidsDistinct :=
  runStatement_update_atom (atom := Table.RowidsDistinct) clock counters parameters target assignments filter
    returning subqueries distinct fun _ _ _ passed => passed_rowidsDistinct passed

/-- For every read image, clock value, counters, parameter list, target, assignments, filter, returning list and
subqueries, and every database whose rowids are in range: if the run of a plain UPDATE is ready, the
effect satisfies "rowids in range" ({name}`Effect.Satisfies`). Any error other than
{name}`ExecutionError.constraintFail` requires nothing. Proof sketch: the data check of the UPDATE
contains {name}`Table.RowidsInRange` of the updated table ({name}`updateReady_parts`). -/
theorem runStatement_update_rowidsInRange (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (inRange : database.RowidsInRange)
    (ready : (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).effect.Satisfies Database.RowidsInRange :=
  runStatement_update_atom (atom := Table.RowidsInRange) clock counters parameters target assignments filter
    returning subqueries inRange fun _ found _ _ => (updateReady_parts (runStatement_update_ready ready found)).2

/-- For every read image, clock value, counters, parameter list, target, assignments, filter, returning list and
subqueries, and every database whose rows are wide: the effect of a plain UPDATE satisfies "rows wide"
({name}`Effect.Satisfies`): every row has one cell for each column. Any error other than
{name}`ExecutionError.constraintFail` requires nothing. The statement does not need to be ready.
Proof sketch: {name}`LiteralData.updated_wide`. -/
theorem runStatement_update_rowsWide (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (wide : database.RowsWide) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).effect.Satisfies Database.RowsWide :=
  runStatement_update_atom (atom := Table.RowsWide) clock counters parameters target assignments filter
    returning subqueries wide fun _ found _ _ => LiteralData.updated_wide ((Database.EveryTable_iff _ _).mp ((Database.RowsWide_iff _).mp wide) _ _ found)

/-- For every read image, clock value, counters, parameter list, target, assignments, filter, returning list and
subqueries, and every database whose rows are stored: the effect of a plain UPDATE satisfies "rows
stored" ({name}`Effect.Satisfies`): every cell is in the stored form of its column. Any error other than
{name}`ExecutionError.constraintFail` requires nothing. The statement does not need to be ready.
Proof sketch: {name}`LiteralData.updated_stored`. -/
theorem runStatement_update_rowsStored (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (stored : database.RowsStored) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).effect.Satisfies Database.RowsStored :=
  runStatement_update_atom (atom := Table.RowsStored) clock counters parameters target assignments filter
    returning subqueries stored fun _ found _ _ => LiteralData.updated_stored ((Database.EveryTable_iff _ _).mp ((Database.RowsStored_iff _).mp stored) _ _ found)

/-- For every read image, limits, clock value, counters, parameter list, target, assignments, filter, returning list
and subqueries, and every database whose rows are aliased and whose catalog is valid under the limits:
the effect of a plain UPDATE satisfies "rows aliased" ({name}`Effect.Satisfies`): the alias cell of every
row is the integer rowid. Any error other than {name}`ExecutionError.constraintFail` requires nothing.
The statement does not need to be ready. Proof sketch: a valid catalog does not generate the alias
column ({name}`Database.aliasUngenerated`); an UPDATE that stores a table has no refused alias
({name}`runStatement_update_atom`), so {name}`LiteralData.updated_aliased` applies. -/
theorem runStatement_update_rowsAliased (limits : Limits) (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (aliased : database.RowsAliased)
    (valid : database.catalog.Valid limits) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database none sourceImage).effect.Satisfies Database.RowsAliased :=
  runStatement_update_atom (atom := Table.RowsAliased) clock counters parameters target assignments filter
    returning subqueries aliased fun _ found accepted _ =>
      LiteralData.updated_aliased ((Database.EveryTable_iff _ _).mp ((Database.RowsAliased_iff _).mp aliased) _ _ found)
        (Database.aliasUngenerated valid found) accepted

end Belay.Sqlite.Model
