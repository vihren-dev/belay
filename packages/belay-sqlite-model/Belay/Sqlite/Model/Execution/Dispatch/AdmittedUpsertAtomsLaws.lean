module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertRowLaws
import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedWriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The upsert statement and the table atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4). An
INSERT with {lit}`ON CONFLICT` clauses or conflict algorithms, without foreign key rules and trigger
programs, stores the table that its last reached row left, or the table before the failed row. So an atom
holds in the database of the effect when it holds for that table. {lit}`runStatement_upsert_atom` says
this for any atom, and {lit}`runStatement_upsert_atom_of_steps` reads the table from the rows with a
step law, so the theorem of each atom only gives the law for one row. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every read image, atom, clock value, counters, parameter list, upsert without rules and database: if every
table of the database has the atom, and for the table at the target the table of the result of the rows
has the entry of the table and the atom, then every table of the database of the effect of
{name}`runStatement` has the atom, on success and on every error, which is more than
{name}`Effect.Satisfies` asks. Proof sketch: the statement stores the table of
{name}`LiteralData.upsertSummary` at the target, with {name}`Database.EachTable.setRows`. -/
theorem runStatement_upsert_atom {atom : Table → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom)
    (summary : ∀ table, database.table target = some table →
      match LiteralData.upsertSummary table (LiteralData.upsertSteps
          (Resolved.statementContext clock counters parameters sourceImage subqueries) (database.keys target table)
          (database.catalog.writePolicy target table.shape algorithm) clauses table
          (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries)
            table.shape.columns rows)) with
      | .ok (final, _) => final.shape = table.shape ∧ atom final
      | .error (_, reached, _) => reached.shape = table.shape ∧ atom reached) :
    (effectDatabase (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).effect).EachTable atom := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact every
  · rename_i table found
    have result := summary table found
    dsimp only
    split
    · rename_i final written run
      rw [run] at result
      obtain ⟨shape, holds⟩ := result
      cases final
      subst shape
      exact every.setRows found holds
    · rename_i reason reached written run
      rw [run] at result
      obtain ⟨shape, holds⟩ := result
      cases reached
      subst shape
      exact every.setRows found holds

/-- For every read image, atom, clock value, counters, parameter list, upsert without rules and database: if every
table of the database has the atom, the queue test ({lit}`queued`) holds for the supplied rows over the table
at the target, and the step law holds, then the effect of {name}`runStatement` satisfies "every table has
the atom" ({name}`Effect.Satisfies`). The step law says: for the table at the target, a table with the
same entry, the atom and the queue test, and a row that {name}`LiteralData.upsertRow` runs to a next table,
the next table has the atom and the queue test for the rest of the queue. Proof sketch:
{name}`runStatement_upsert_atom` with {name}`LiteralData.upsertSummary_atom`, where the atom also keeps
the entry of the table. -/
theorem runStatement_upsert_satisfies_of_steps {atom : Table → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom) (queued : Table → List (List Value) → Table → Prop)
    (start : ∀ table, database.table target = some table →
      queued table (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries)
        table.shape.columns rows) table)
    (step : ∀ table, database.table target = some table → ∀ (current next : Table) (values : List Value)
      (rest : List (List Value)) (written : Option Row), current.shape = table.shape → atom current →
      queued table (values :: rest) current →
      LiteralData.upsertRow (Resolved.statementContext clock counters parameters sourceImage subqueries)
        (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses current
        values = .ok (next, written) → atom next ∧ queued table rest next) :
    (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom := by
  refine Effect.satisfies_of_effectDatabase (runStatement_upsert_atom clock counters parameters target rows clauses
    returning algorithm subqueries every fun table found => ?_)
  have result := LiteralData.upsertSummary_atom (atom := fun current => current.shape = table.shape ∧ atom current)
    (Resolved.statementContext clock counters parameters sourceImage subqueries) (database.keys target table)
    (database.catalog.writePolicy target table.shape algorithm) clauses (queued table)
    (fun current next values rest written good ahead run =>
      have kept := step table found current next values rest written good.1 good.2 ahead run
      ⟨LiteralData.upsertRow_shape run, ⟨(LiteralData.upsertRow_shape run).trans good.1, kept.1⟩, kept.2⟩)
    _ table ⟨rfl, (Database.EveryTable_iff _ _).mp every _ table found⟩ (start table found)
  rcases summary : LiteralData.upsertSummary table (LiteralData.upsertSteps
      (Resolved.statementContext clock counters parameters sourceImage subqueries) (database.keys target table)
      (database.catalog.writePolicy target table.shape algorithm) clauses table
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries)
        table.shape.columns rows)) with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    simp only [summary] at result ⊢ <;> exact ⟨result.1, result.2.2⟩

/-! The upsert and the five table atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4). An upsert is
an INSERT with {lit}`ON CONFLICT` clauses or conflict algorithms, without foreign key rules and trigger
programs. Each theorem says: if the atom holds in the database, the effect of {lit}`runStatement` keeps
it, on success and on an error with {lit}`ExecutionError.constraintFail`. "Rowids distinct" needs
nothing more. The other four atoms assume that the run is ready ({lit}`StatementRun.ready`): the data
check of the upsert ({lit}`LiteralData.upsertReady`) gives the width and the stored form of the supplied
rows and the range of the rowids that the rows reach. "Rows aliased" also needs a valid catalog, which
says that the column of a rowid alias is not generated. -/

/-- For every read image, clock value, counters, parameter list, target, rows of cells, clauses, returning list,
algorithm and subqueries, and every database whose rowids are distinct: the effect of an upsert without
rules satisfies "rowids distinct" ({name}`Effect.Satisfies`): the database of a success and that of an
error with {name}`ExecutionError.constraintFail` have distinct rowids in every table. Any other error
requires nothing. The statement does not need to be ready. Proof sketch: each row that stores a table
checks {name}`LiteralData.rowidsDistinct` ({name}`LiteralData.upsertRow_distinct`). -/
theorem runStatement_upsert_rowidsDistinct (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) {database : Database} (distinct : database.RowidsDistinct) :
    (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies Database.RowidsDistinct :=
  runStatement_upsert_satisfies_of_steps (atom := Table.RowidsDistinct) clock counters parameters target rows
    clauses returning algorithm subqueries distinct (fun _ _ _ => True) (fun _ _ => trivial)
    fun _ _ _ _ _ _ _ _ good _ run => ⟨(LiteralData.upsertRow_distinct good run).2, trivial⟩

/-- For every read image, clock value, counters, parameter list, target, rows of cells, clauses, returning list,
algorithm and subqueries, and every database whose rowids are in range: if the run of an upsert without
rules is ready, the effect satisfies "rowids in range" ({name}`Effect.Satisfies`). Any error other than
{name}`ExecutionError.constraintFail` requires nothing. Proof sketch: the data check of the upsert
bounds the rowids of the table after every reached row ({name}`upsertReady_parts`,
{name}`LiteralData.upsertBounded_step`), and the table before a failed row is the one after the row
before. -/
theorem runStatement_upsert_rowidsInRange (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) {database : Database} (inRange : database.RowidsInRange)
    (ready : (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies Database.RowidsInRange :=
  runStatement_upsert_satisfies_of_steps (atom := Table.RowidsInRange) clock counters parameters target rows
    clauses returning algorithm subqueries inRange
    (fun table queue current => LiteralData.upsertBounded (LiteralData.upsertSteps
      (Resolved.statementContext clock counters parameters sourceImage subqueries) (database.keys target table)
      (database.catalog.writePolicy target table.shape algorithm) clauses current queue) = true)
    (fun _ found => (upsertReady_parts (runStatement_upsert_ready ready found)).2.2.2)
    fun _ _ _ _ _ _ _ _ _ ahead run => LiteralData.upsertBounded_step run ahead

/-- For every read image, clock value, counters, parameter list, target, rows of cells, clauses, returning list,
algorithm and subqueries, and every database whose rows are wide: if the run of an upsert without rules
is ready, the effect satisfies "rows wide" ({name}`Effect.Satisfies`): every row has one cell for each
column. Any error other than {name}`ExecutionError.constraintFail` requires nothing. Proof sketch: the
data check of the upsert gives the width of each supplied row ({name}`upsertReady_parts`); each row
of a table after a reached row has an origin that keeps the width ({name}`LiteralData.upsertOrigin_wide`,
{name}`LiteralData.upsertRow_rowsOk`). -/
theorem runStatement_upsert_rowsWide (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) {database : Database} (wide : database.RowsWide)
    (ready : (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies Database.RowsWide :=
  runStatement_upsert_satisfies_of_steps (atom := Table.RowsWide) clock counters parameters target rows
    clauses returning algorithm subqueries wide
    (fun table queue _ => ∀ values ∈ queue, values.length = table.shape.columns.length)
    (fun _ found => (upsertReady_parts (runStatement_upsert_ready ready found)).2.1)
    fun _ _ _ _ values _ _ same good ahead run =>
      ⟨(Table.rowsWide_iff_forall _).mpr (LiteralData.upsertRow_rowsOk (fun shape row => row.values.length = shape.columns.length)
        ((Table.rowsWide_iff_forall _).mp good)
        (fun _ origin => LiteralData.upsertOrigin_wide good (same ▸ ahead values (List.mem_cons_self ..)) origin)
        run).2, fun other member => ahead other (List.mem_cons_of_mem _ member)⟩

/-- For every read image, clock value, counters, parameter list, target, rows of cells, clauses, returning list,
algorithm and subqueries, and every database whose rows are stored: if the run of an upsert without
rules is ready, the effect satisfies "rows stored" ({name}`Effect.Satisfies`): every cell is in the
stored form of its column. Any error other than {name}`ExecutionError.constraintFail` requires nothing.
Proof sketch: the data check of the upsert gives {name}`LiteralData.aliasReady` and the stored form of
each supplied row ({name}`upsertReady_parts`); each row of a table after a reached row has an origin
that keeps it ({name}`LiteralData.upsertOrigin_stored`, {name}`LiteralData.upsertRow_rowsOk`). -/
theorem runStatement_upsert_rowsStored (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) {database : Database} (stored : database.RowsStored)
    (ready : (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies Database.RowsStored :=
  runStatement_upsert_satisfies_of_steps (atom := Table.RowsStored) clock counters parameters target rows
    clauses returning algorithm subqueries stored
    (fun table queue _ => ∀ values ∈ queue, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
      table.shape.columns[position]? = some column → values[position]? = some value →
        Value.store column.affinity value = value)
    (fun _ found => (upsertReady_parts (runStatement_upsert_ready ready found)).2.2.1)
    fun _ found _ _ values _ _ same good ahead run =>
      ⟨(Table.RowsStored_iff_forall _).mpr (LiteralData.upsertRow_rowsOk (fun shape row => row.Stored shape.columns)
        ((Table.RowsStored_iff_forall _).mp good)
        (fun _ origin => LiteralData.upsertOrigin_stored good
          (same ▸ (upsertReady_parts (runStatement_upsert_ready ready found)).1)
          (same ▸ ahead values (List.mem_cons_self ..)) origin) run).2,
        fun other member => ahead other (List.mem_cons_of_mem _ member)⟩

/-- For every read image, limits, clock value, counters, parameter list, target, rows of cells, clauses, returning
list, algorithm and subqueries, and every database whose rows are aliased and whose catalog is valid under
the limits: if the run of an upsert without rules is ready, the effect satisfies "rows aliased"
({name}`Effect.Satisfies`): the alias cell of every row is the integer rowid. Any error other than
{name}`ExecutionError.constraintFail` requires nothing. Proof sketch: a valid catalog does not generate
the alias column ({name}`Database.aliasUngenerated`), the data check of the upsert gives the width of
each supplied row ({name}`upsertReady_parts`), and each row of a table after a reached row has an origin
that is aliased ({name}`LiteralData.upsertOrigin_aliased`, {name}`LiteralData.upsertRow_rowsOk`). -/
theorem runStatement_upsert_rowsAliased (limits : Limits) (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (aliased : database.RowsAliased) (valid : database.catalog.Valid limits)
    (ready : (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).ready = true) :
    (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies Database.RowsAliased :=
  runStatement_upsert_satisfies_of_steps (atom := Table.RowsAliased) clock counters parameters target rows
    clauses returning algorithm subqueries aliased
    (fun table queue _ => ∀ values ∈ queue, values.length = table.shape.columns.length)
    (fun _ found => (upsertReady_parts (runStatement_upsert_ready ready found)).2.1)
    fun _ found _ _ values _ _ same good ahead run =>
      ⟨(Table.RowsAliased_iff_forall _).mpr (LiteralData.upsertRow_rowsOk (fun shape row => row.Aliased shape.rowidAlias)
        ((Table.RowsAliased_iff_forall _).mp good)
        (fun _ origin => LiteralData.upsertOrigin_aliased good (same ▸ Database.aliasUngenerated valid found)
          (same ▸ ahead values (List.mem_cons_self ..)) origin) run).2,
        fun other member => ahead other (List.mem_cons_of_mem _ member)⟩

end Belay.Sqlite.Model
