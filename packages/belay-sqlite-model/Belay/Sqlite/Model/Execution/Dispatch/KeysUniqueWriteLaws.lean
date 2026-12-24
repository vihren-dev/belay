module

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Mutation.Exec
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.UniqueKeyLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineStepLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The theorem of the atom "keys unique" (ADR 0022, D3, slice 2) for an INSERT with
{lit}`ON CONFLICT` clauses or a conflict algorithm (upsert) without the row engine: INSERT OR
IGNORE, OR REPLACE, ON CONFLICT DO NOTHING and DO UPDATE. Each row either keeps the table or
stores a table that passed {lit}`LiteralData.checkedRow`, so every table that the rows reach
keeps the atom, also the table before a failed row, which a FAIL failure keeps. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}
/-- For every read image, clock value, counters, parameter list, INSERT with {lit}`ON CONFLICT` clauses or a conflict
algorithm without foreign key rules and trigger programs ({lean}`(none : Option Resolved.WriteRules)`),
and database: if the database satisfies {name}`Database.KeysUnique`, the database of the effect of
{name}`runStatement` satisfies it too, on success and on every error, which is more than
{name}`Effect.Satisfies` for {name}`Database.KeysUnique` asks. It assumes nothing about the support check. Proof sketch: the
statement stores the table of {name}`LiteralData.upsertSummary` at the target, which satisfies
the atom ({name}`LiteralData.upsertSummary_keysUnique`), with {name}`Database.KeysUnique.setRows`. -/
theorem runStatement_upsert_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (unique : database.KeysUnique) :
    (effectDatabase (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).effect).KeysUnique := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact unique
  · rename_i table found
    have summary := LiteralData.upsertSummary_keysUnique (Resolved.statementContext clock counters parameters sourceImage subqueries)
      (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns rows)
      (by rw [Database.keys_eq]; exact (Database.EveryTable_iff _ _).mp unique target table found)
    dsimp only
    split
    · rename_i final written result
      rw [result] at summary
      exact unique.setRows found (summary.frame rfl fun _ member => by rwa [Database.keys_eq])
    · rename_i reason reached written result
      rw [result] at summary
      exact unique.setRows found (summary.frame rfl fun _ member => by rwa [Database.keys_eq])

/-- For every rules, clock value, target, work, database, flag and algorithm: if the database
satisfies {name}`Database.KeysUnique`, the database of the effect of {name}`rowsKeys` satisfies
it. Proof sketch: {name}`rowsKeys_holds` for {name}`keysUniqueFacts`. -/
theorem rowsKeys_keysUnique (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork)
    {database : Database} (unique : database.KeysUnique) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (effectDatabase (rowsKeys rules clock target work database plain algorithm).effect).KeysUnique :=
  (Database.keysUnique_iff_every _).mpr <| rowsKeys_holds keysUniqueFacts.laws rules clock target work ((Database.keysUnique_iff_every _).mp unique) plain algorithm

/-- For every rules, clock value, positions and database: if the database satisfies
{name}`Database.KeysUnique` and its catalog meets the condition of DROP at the positions
({name}`Catalog.DropCondition`), the database of the effect of {name}`dropKeys` satisfies it.
Proof sketch: {name}`dropKeys_holds` for {name}`keysUniqueFacts`, with
{name}`Database.KeysUnique.drop` after the DELETE, whose catalog is the input catalog. -/
theorem dropKeys_keysUnique (rules : Resolved.WriteRules) (clock : Int) (positions : List Nat)
    {database : Database} (unique : database.KeysUnique) (condition : database.catalog.DropCondition positions) :
    (effectDatabase (dropKeys rules clock positions database).effect).KeysUnique :=
  (Database.keysUnique_iff_every _).mpr <| dropKeys_holds keysUniqueFacts.laws rules clock positions ((Database.keysUnique_iff_every _).mp unique)
    fun _ same kept => (Database.keysUnique_iff_every _).mp <| Database.KeysUnique.drop ((Database.keysUnique_iff_every _).mpr kept) (same ▸ condition)

/-- For every database, position, table and result table: if the database satisfies
{name}`Database.KeysUnique` and has the table at the position, the effect of
{name}`checkedWrite` of the result over the keys of the position ({name}`Database.keys`)
satisfies {name}`Effect.Satisfies` for {name}`Database.KeysUnique`. Proof sketch: a stored result passed
{name}`LiteralData.constraints` for the keys, so {name}`Table.constraints_iff` gives the atom of
its rows, and {name}`Database.KeysUnique.setRows` stores them; a failure keeps the database. -/
theorem checkedWrite_keysUnique {database : Database} (unique : database.KeysUnique) {target : Nat} {table : Table}
    (found : database.table target = some table) (result : Table) :
    (checkedWrite database target (database.keys target table) result).Satisfies Database.KeysUnique := by
  unfold checkedWrite
  split
  · rename_i passed
    simp only [Bool.and_eq_true] at passed
    have stored := ((Table.constraints_iff _ result).mp passed.1).2.2.2
    exact Effect.satisfies_of_effectDatabase (unique.setRows found (stored.frame rfl fun _ member => by rwa [Database.keys_eq]))
  · exact Effect.satisfies_of_database unique rfl

/-- For every database, position, table, rows and result table: if the database satisfies
{name}`Database.KeysUnique` and has the table at the position, the effect of
{name}`insertOutcome` over the keys of the position satisfies {name}`Effect.Satisfies` for {name}`Database.KeysUnique`. Proof
sketch: a refused rowid alias fails with the input database, and every other case is
{name}`checkedWrite_keysUnique`. -/
theorem insertOutcome_keysUnique {database : Database} (unique : database.KeysUnique) {target : Nat} {table : Table}
    (found : database.table target = some table) (rows : List (List Value)) (result : Table) :
    (insertOutcome database target (database.keys target table) table rows result).Satisfies Database.KeysUnique := by
  unfold insertOutcome
  split
  · dsimp only
    split <;> exact Effect.satisfies_of_database unique rfl
  · exact checkedWrite_keysUnique unique found result

/-! The theorems of the atom "keys unique" (ADR 0022, D3, slice 2) for plain INSERT, UPDATE and
DELETE, the writes without the row engine (no foreign keys checked and no trigger programs), and
for the statements that write no row: a query, a setting, a prepare error, BEGIN, COMMIT and
ROLLBACK. -/

/-- For every read image, clock value, counters, parameter list, plain INSERT (no foreign key rules and no trigger
programs: {lean}`(none : Option Resolved.WriteRules)`) and database: if the database satisfies
{name}`Database.KeysUnique`, the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. It assumes nothing about the support check. Proof sketch: a missing
table fails with the input database, and otherwise the effect is
{name}`insertOutcome_keysUnique`. -/
theorem runStatement_insert_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (rows : List (List Resolved.Cell)) (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query)
    {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact Effect.satisfies_of_database unique rfl
  · rename_i table found
    exact insertOutcome_keysUnique unique found _ _

/-- For every read image, clock value, counters, parameter list, plain UPDATE (no foreign key rules and no trigger
programs) and database: if the database satisfies {name}`Database.KeysUnique`, the effect of
{name}`runStatement` satisfies {name}`Effect.Satisfies` for {name}`Database.KeysUnique`. It assumes nothing about the support
check. Proof sketch: a missing table and a refused rowid alias fail with the input database,
and otherwise the effect is {name}`checkedWrite_keysUnique`. -/
theorem runStatement_update_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none) database none sourceImage).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, updateOutcome, Option.map_none, StatementRun.withKeys]
  split
  · exact Effect.satisfies_of_database unique rfl
  · rename_i table found
    split
    · exact Effect.satisfies_of_database unique rfl
    · exact checkedWrite_keysUnique unique found _

/-- For every read image, clock value, counters, parameter list, plain DELETE (no foreign key rules and no trigger
programs) and database: if the database satisfies {name}`Database.KeysUnique`, the effect of
{name}`runStatement` satisfies {name}`Effect.Satisfies` for {name}`Database.KeysUnique`. It assumes nothing about the support
check. Proof sketch: DELETE stores a filter of the rows ({name}`LiteralData.deleted`), a
sublist ({name}`Table.KeysUnique.sublist`). -/
theorem runStatement_delete_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query)
    {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.delete target filter returning subqueries none) database none sourceImage).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact Effect.satisfies_of_database unique rfl
  · rename_i table found
    refine Effect.satisfies_of_effectDatabase (unique.setRows found ?_)
    exact ((Database.EveryTable_iff _ _).mp unique target table found).sublist (LiteralData.deleted_rows_sublist _ table _)

/-- For every database and query run, the database of {name}`queryEffect` is the database: a
query writes no row. Proof sketch: each failure and the success of
{name}`queryEffect` carry the database. -/
theorem effectDatabase_queryEffect (database : Database) (run : Option (Resolved.SourceRows × Resolved.QueryRun)) :
    effectDatabase (queryEffect database run) = database := by
  unfold queryEffect
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl

/-- For every dispatch answer the query keeps the database. Each definite error
carries the input database. A refusal or fallback uses the fixed-source effect.
Proof sketch: reduce each answer to its query-effect or fixed-source branch. -/
theorem effectDatabase_dispatchedEffect (db : Database) (ran : Option (Resolved.SourceRows ×
    Resolved.QueryRun)) (answer : Option Resolved.NestedAnswer) :
    effectDatabase (dispatchedEffect db ran answer) = db := by
  cases answer with
  | none => exact effectDatabase_queryEffect _ _
  | some answer => cases answer <;> first | exact effectDatabase_queryEffect _ _ | rfl

/-- For every read image, clock value, counters, parameter list, database and statement that writes no row (a query,
a setting, a prepare error, BEGIN, COMMIT or ROLLBACK): the database of the effect of
{name}`runStatement` is the database. BEGIN, COMMIT and ROLLBACK change the connection, not the
effect ({lit}`advanceWith`). Proof sketch: for each form, {name}`step` gives the database on
success and on its error ({name}`effectDatabase_queryEffect` for a query). -/
theorem runStatement_keeps_database (clock : Int) (counters : Counters) (parameters : List Value) (database : Database)
    (statement : Resolved.Statement)
    (writesNone : (∃ query subqueries, statement = .query query subqueries) ∨ (∃ setting on, statement = .setting setting on) ∨
      (∃ error, statement = .prepareError error) ∨ statement = .begin ∨ statement = .commit ∨ statement = .rollback) :
    effectDatabase (runStatement clock counters parameters statement database none sourceImage).effect = database := by
  rcases writesNone with ⟨query, subqueries, same⟩ | ⟨setting, on, same⟩ | ⟨error, same⟩ | same | same | same <;>
    subst same <;> simp only [runStatement, step] <;>
    first | exact effectDatabase_dispatchedEffect _ _ _ | rfl

/-- For every read image, clock value, counters, parameter list, database and statement that writes no row (a query,
a setting, a prepare error, BEGIN, COMMIT or ROLLBACK): if the database satisfies
{name}`Database.KeysUnique`, the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. Proof sketch: {name}`runStatement_keeps_database`. -/
theorem runStatement_writesNone_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) {database : Database}
    (unique : database.KeysUnique) (statement : Resolved.Statement)
    (writesNone : (∃ query subqueries, statement = .query query subqueries) ∨ (∃ setting on, statement = .setting setting on) ∨
      (∃ error, statement = .prepareError error) ∨ statement = .begin ∨ statement = .commit ∨ statement = .rollback) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.KeysUnique :=
  Effect.satisfies_of_database unique (runStatement_keeps_database clock counters parameters database statement writesNone)

/-- For every database, target, keys, table, supplied rows and result table: if the write of
the result succeeds, it gives the database with the rows of the result stored at the target.
Proof sketch: split the data-domain check and the checked write; each failing branch is an error,
and the successful branch stores the rows. -/
theorem insertOutcome_ok {database : Model.Database} {target : Nat} {keys : List UniqueKey}
    {table : Table} {rows : List (List Value)} {result : Table} {after : Model.Database}
    (ok : insertOutcome database target keys table rows result = .ok after) :
    after = database.setRows target result.rows := by
  unfold insertOutcome at ok
  split at ok
  · dsimp only at ok
    split at ok <;> cases ok
  · unfold checkedWrite at ok
    split at ok
    · cases ok; rfl
    · cases ok

end Belay.Sqlite.Model
