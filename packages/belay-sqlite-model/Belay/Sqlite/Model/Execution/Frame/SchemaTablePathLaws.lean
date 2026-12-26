module

public import Belay.Sqlite.Model.Execution.Dispatch.CreateSchemaSuccessLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CatalogChangeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ControlRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CreateObjectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CreateSchemaSuccessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ExecutionEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepCatalogLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.ConnectionShelterLaws
import all Belay.Sqlite.Model.Execution.Frame.PlainWriteFrameLaws
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every step that resolves to CREATE TABLE AS SELECT and every execution
that succeeds, the new database has the prepared catalog and keeps each old table.
The connection changes only its database and possibly its counters. Proof sketch:
recover the successful effect and use the materialization frame for that effect. -/
theorem runScriptStep_createTableAs_frame {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {next : Connection} {others : List StatementExecution} {target : Nat} {name : Identifier}
    {shape : CatalogTable} {flexible : List Bool} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {after : ResolveState}
    (step : runScriptStep context clock index connection statement parameters = .continued output next others)
    (found : resolveStatement context connection.resolveState statement =
      .ok (.createTableAs target name shape flexible query subqueries, after)) :
    ∀ execution ∈ (RunStep.continued output next others).executions, execution.output.isError = false →
      ∃ (database : Database) (counters : Counters),
        execution.next = { connection with state := { connection.state with database, counters } } ∧
        database.catalog = connection.state.database.catalog.createTableWithSequence name shape ∧
        ∀ old data, connection.state.database.table old = some data → database.table old = some data := by
  obtain ⟨value, effects⟩ := runScriptStep_execution_effects step found (by rw [Resolved.Statement.isControl_eq])
  intro execution member noError
  obtain ⟨run, db, listed, effect, nextEq⟩ := effects execution member noError
  rw [effect] at listed
  let reads := (Resolved.Statement.createTableAs target name shape flexible query subqueries).counterReads
  exact ⟨db, _, nextEq, runStatement_createTableAs_success (clock := value)
    (counters := connection.state.counters.view reads) (parameters := parameters)
    (target := target) (name := name) (shape := shape) (flexible := flexible) (query := query)
    (subqueries := subqueries) (database := connection.state.database) (initial := none)
    (image := connection.state.database) (images := none) listed⟩

/-- For every continuing statement and each of its executions with a non-error output,
the next connection has the resolution state returned by {name}`resolveStatement`.
This includes every production of INSERT SELECT and CREATE TABLE AS SELECT.
An error imposes no condition.
Proof sketch: a successful ordinary step has the catalog of its resolved effect. The
alternative productions of an INSERT change only its target rows. Materialization
publishes the same catalog for each successful order. Transaction control
and setting statements have one execution, whose snapshot and settings follow the
transition of the resolver. -/
theorem runScriptStep_resolveState {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {c next : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {others : List StatementExecution} {resolved : Resolved.Statement} {after : ResolveState}
    (found : resolveStatement context c.resolveState statement = .ok (resolved, after))
    (step : runScriptStep context clock index c statement parameters = .continued output next others)
    {execution : StatementExecution} (member : execution ∈ (RunStep.continued output next others).executions)
    (ok : execution.output.isError = false) : execution.next.resolveState = after := by
  have stateEq := (resolveStatement_certificate context _ _ _ _ found).after
  by_cases single : resolved.fromQuery = false
  · obtain rfl := runScriptStep_others step found single
    simp only [RunStep.executions, List.mem_singleton] at member
    subst execution
    change next.resolveState = after
    change output.isError = false at ok
    by_cases ordinary : resolved.isControl = false
    · obtain ⟨value, database, _, success, rfl⟩ := runScriptStep_effect found ordinary step ok
      have notSetting : ∀ setting on, resolved ≠ .setting setting on := by
        intro setting on equal
        subst resolved
        simp [Resolved.Statement.isControl_eq] at ordinary
      have catalog := (literalStep_success_catalog notSetting success).1
      rw [stateEq, ResolveState.after_of_isControl _ ordinary]
      simp [Connection.resolveState, catalog]
    · obtain ⟨actual, after', value, same, _, _, _, observed, transition⟩ := runScriptStep_ran step
      rw [found] at same
      cases same
      rw [transition, stateEq]
      rw [observed] at ok
      cases resolved <;> simp only [Resolved.Statement.isControl_eq] at ordinary <;> try contradiction
      all_goals try cases ‹Syntax.PragmaSetting›
      all_goals cases snapshot : c.state.snapshot <;>
        simp [ResolveState.after_begin, ResolveState.after_commit, ResolveState.after_rollback,
          ResolveState.after_setting, ResolveState.set_eq, Connection.resolveState,
          Connection.afterStep, advanceRun, advanceWith, SqlTransition.counted, snapshot, SqlState.statementRun,
          runStatement, Model.step, SqlState.publish, Output.ofStep, haltError, SqlState.finish, Output.isError] at *
  · rcases Resolved.Statement.fromQuery_form (by simpa using single) with
      ⟨target, cells, source, clauses, returning, algorithm, subqueries, rfl⟩ |
      ⟨target, name, table, flexible, query, subqueries, rfl⟩
    · obtain ⟨rows, counters, written⟩ := runScriptStep_insertSelect_frame step found execution member ok
      rw [written, stateEq, ResolveState.after_of_isControl _ (by rw [Resolved.Statement.isControl_eq])]
      simp [Connection.resolveState, Database.setRows_catalog, Resolved.Statement.applyCatalog_eq]
    · obtain ⟨_, _, written, catalog, _⟩ := runScriptStep_createTableAs_frame step found execution member ok
      rw [written, stateEq, ResolveState.after_of_isControl _ (by rw [Resolved.Statement.isControl_eq])]
      simp [Connection.resolveState, catalog, Resolved.Statement.applyCatalog_eq]

/-- The resolution state after the first {lit}`count` statements of a resolved script,
starting at {lit}`initial`. Use zero for the state before the script. A count greater
than the script length gives the final state. -/
def ResolveState.atPrefix (initial : ResolveState) (resolved : List Resolved.Statement)
    (count : Nat) : ResolveState :=
  (resolved.take count).foldl ResolveState.after initial

/-- For every script that resolves, folding the transitions of its resolved statements
from the initial resolution state gives the final state, and there is one resolved statement per input. Proof sketch: the resolver
certificate identifies the first transition, and induction covers the remaining script. -/
theorem resolveFrom_final {context : ResolveContext} {index : Nat} {initial final : ResolveState}
    {script : List Syntax.Statement} {resolved : List Resolved.Statement}
    (found : resolveFrom context index initial script = .ok (resolved, final)) :
    resolved.foldl ResolveState.after initial = final ∧ resolved.length = script.length := by
  induction script generalizing index initial resolved with
  | nil => cases found; exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    simp only [resolveFrom, bind, Except.bind] at found
    split at found
    · contradiction
    · rename_i first next firstOk
      split at found
      · contradiction
      · rename_i tail tailOk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj found)
        rw [List.foldl_cons, ← (resolveStatement_certificate context _ _ _ _ firstOk).after]
        obtain ⟨finalEq, len⟩ := ih tailOk
        exact ⟨finalEq, congrArg Nat.succ len⟩

/-- For every script that resolves and every position containing a statement, the
resolved list contains a statement there. Resolving the original statement at that
prefix gives that resolved statement and the state of the next prefix. Proof sketch:
induct on the script and position together. The resolver certificate gives the first
transition and the induction hypothesis gives the remaining ones. -/
theorem resolveFrom_atPrefix {context : ResolveContext} {index : Nat} {initial final : ResolveState}
    {script : List Syntax.Statement} {resolved : List Resolved.Statement} {n : Nat} {stmt : Syntax.Statement}
    (found : resolveFrom context index initial script = .ok (resolved, final))
    (atStmt : script[n]? = some stmt) :
    ∃ r, resolved[n]? = some r ∧ resolveStatement context (initial.atPrefix resolved n) stmt =
      .ok (r, initial.atPrefix resolved (n + 1)) := by
  induction script generalizing index initial resolved n with
  | nil => simp at atStmt
  | cons head rest ih =>
    simp only [resolveFrom, bind, Except.bind] at found
    split at found
    · contradiction
    · rename_i first next firstOk
      split at found
      · contradiction
      · rename_i tail tailOk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj found)
        have nextEq := (resolveStatement_certificate context _ _ _ _ firstOk).after
        subst next
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atStmt
          subst stmt
          exact ⟨first, rfl, firstOk⟩
        | succ n =>
          obtain ⟨r, atR, resolveR⟩ := ih tailOk (by simpa using atStmt)
          exact ⟨r, atR, resolveR⟩

/-! Locate the positions at which a migration needs a success proof from its caller. -/

/-- The positions in the resolved script whose success the schema check cannot certify.
An empty list certifies every step. Each step uses its own input resolution state. -/
def ResolveState.uncheckedSteps (initial : ResolveState) : List Resolved.Statement → List Nat
  | [] => []
  | first :: rest =>
    let later := ((initial.after first).uncheckedSteps rest).map (· + 1)
    if first.succeedsBySchema initial then later else 0 :: later

/-- If the schema check fails at a position containing a resolved statement, that
position occurs in {name}`ResolveState.uncheckedSteps`. Proof sketch: the first
position uses the initial state. The remaining positions use the successor state. -/
theorem ResolveState.mem_uncheckedSteps {initial : ResolveState} {path : List Resolved.Statement}
    {r : Resolved.Statement} {n : Nat} (atR : path[n]? = some r)
    (failed : r.succeedsBySchema (initial.atPrefix path n) = false) : n ∈ initial.uncheckedSteps path := by
  induction path generalizing n initial with
  | nil => simp at atR
  | cons first rest ih =>
    cases n with
    | zero => cases atR; simp [uncheckedSteps, show r.succeedsBySchema initial = false from failed]
    | succ n =>
      have earlier := ih (initial := initial.after first) (n := n) (by simpa using atR) failed
      unfold uncheckedSteps
      split <;> simp [earlier]

/-! A one-statement frame check for callers that follow a single table across a migration. -/

/-- The position of a table after a statement whose effects preserve its definition and rows.
Give the catalog before the statement so a catalog rewrite can compare table definitions.
For a plain DROP the result counts the surviving objects below the table. A DROP or
rename can change the stored sequence rows, so this check excludes that table. A result of
{lean}`(none : Option Nat)` means the check gives no guarantee. -/
def Resolved.Statement.keeps (statement : Resolved.Statement) (catalog : Catalog) (position : Nat) : Option Nat :=
  match statement with
  | .begin | .commit | .setting .. | .query .. | .createTable .. | .createTableAs .. => some position
  | .insertSelect target _ _ _ _ _ _ none => if position = target then none else some position
  | .drop positions none =>
    if ((catalog.drop positions).findTable Catalog.sequenceName).map Prod.fst = some (keptBelow positions position) then none
    else if positions.contains position then none else some (keptBelow positions position)
  | .rewrite renamed =>
    if (renamed.findTable Catalog.sequenceName).map Prod.fst = some position then none
    else if renamed.tableAt position == catalog.tableAt position then some position else none
  | .insert .. | .update .. | .delete .. =>
    statement.plainWriteTarget.bind fun target => if position = target then none else some position
  | .insertSelect _ _ _ _ _ _ _ (some _) | .drop _ (some _) | .rollback | .createView .. | .createIndex ..
  | .createTrigger .. | .addColumn .. | .dropColumn .. | .prepareError _ | .upsert .. => none

/-- With no alternative executions, every member of the step reaches the given next connection.
Proof sketch: the execution list is a singleton, so membership identifies the execution. -/
private theorem singleConnection {output : Output} {next : Connection} {execution : StatementExecution}
    (mem : execution ∈ (RunStep.continued output next []).executions) : execution.next = next := by
  simp only [RunStep.executions, List.mem_singleton] at mem
  rw [mem]

/-- For every statement that resolves and continues, if {name}`Resolved.Statement.keeps` gives a
destination for a table in the input database, each successful execution holds the same table
at the destination. It preserves the definition and rows and makes no claim about other tables
or counters. Proof sketch: control statements and reads preserve the database. The frame law
of each write gives its target rows, the position after a drop or the catalog after a rewrite.
The INSERT from a query law applies to each of its possible executions. -/
theorem runScriptStep_keepsTable {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {c next : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {others : List StatementExecution} {resolved : Resolved.Statement} {after : ResolveState}
    {position destination : Nat} {table : Table}
    (resolution : resolveStatement context c.resolveState statement = .ok (resolved, after))
    (kept : resolved.keeps c.state.database.catalog position = some destination)
    (present : c.state.database.table position = some table)
    (step : runScriptStep context clock index c statement parameters = .continued output next others)
    {found : StatementExecution} (member : found ∈ (RunStep.continued output next others).executions)
    (ok : found.output.isError = false) : found.next.state.database.table destination = some table := by
  unfold Resolved.Statement.keeps at kept
  split at kept
  · cases kept
    rw [runScriptStep_begin_eq resolution] at step
    split at step <;> cases step <;> rw [singleConnection member] <;> exact present
  · cases kept
    rw [runScriptStep_commit_eq resolution] at step
    split at step <;> cases step <;> rw [singleConnection member] <;> exact present
  · cases kept
    rw [runScriptStep_setting_eq resolution] at step
    cases step
    rw [singleConnection member]
    rename_i setting on
    cases setting <;> exact present
  · cases kept
    obtain ⟨rfl, rfl⟩ := runScriptStep_readOnly_keeps resolution (Or.inl ⟨_, _, rfl⟩) step
    rw [singleConnection member]
    exact present
  · cases kept
    rw [runScriptStep_createTable_eq resolution] at step
    split at step
    · cases step
      rw [singleConnection member]
      simp only [Database.createTableWithSequence_eq]
      split
      · exact Database.table_createTable _ _ (Database.table_createTable _ _ present)
      · exact Database.table_createTable _ _ present
    · cases step
  · cases kept
    obtain ⟨_, _, written, _, framed⟩ := runScriptStep_createTableAs_frame step resolution found member ok
    rw [written]
    exact framed _ _ present
  · split at kept <;> try contradiction
    rename_i distinct
    cases kept
    obtain ⟨rows, _, nextEq⟩ := runScriptStep_insertSelect_frame step resolution found member ok
    rw [nextEq]
    exact (Database.table_setRows_other _ rows distinct).trans present
  · split at kept <;> try contradiction
    rename_i other
    split at kept <;> try contradiction
    rename_i survives
    cases kept
    rw [runScriptStep_dropPlain_eq resolution] at step
    cases step
    rw [singleConnection member]
    simp only [Connection.withDatabase, Database.dropWithSequence_eq]
    rw [Database.editSequence_table]
    · exact (Database.table_drop_kept _ _ (by simpa using survives)).trans present
    · intro index shape lookup same
      rw [Database.drop_catalog] at lookup
      exact other (by rw [lookup, same]; rfl)
  · split at kept <;> try contradiction
    rename_i other
    split at kept <;> try contradiction
    rename_i equal
    cases kept
    rw [runScriptStep_rewrite_eq resolution] at step
    dsimp only at step
    split at step <;> cases step
    rw [singleConnection member]
    simp only [Connection.withDatabase, Database.renameWithSequence_eq]
    rw [Database.editSequence_table]
    · simpa only [Database.table_eq, eq_of_beq equal] using present
    · intro index shape lookup same
      dsimp only at lookup
      exact other (by rw [lookup, same]; rfl)
  all_goals try contradiction
  all_goals
    obtain ⟨target, plain, destinationEq⟩ := Option.bind_eq_some_iff.mp kept
    split at destinationEq <;> try contradiction
    rename_i distinct
    cases destinationEq
    obtain ⟨rfl, _, _, _, write⟩ := runScriptStep_plainWrite_frame resolution plain step
    rw [singleConnection member]
    rcases write with same | ⟨rows, updated⟩
    · simpa only [same] using present
    · rw [updated, Database.table_setRows_other _ rows distinct]
      exact present

/-! Follow an original table through the resolved prefixes of a script. -/

/-- Follow a table through the first statements of a resolved script. Zero gives its
initial position. After the end of the script the result stays at the final position.
{lean}`(none : Option Nat)` means a statement could change the table. -/
def ResolveState.tablePosition (initial : ResolveState) (resolved : List Resolved.Statement)
    (count position : Nat) : Option Nat :=
  match count, resolved with
  | 0, _ | _, [] => some position
  | n + 1, first :: rest => (first.keeps initial.catalog position).bind fun moved =>
    (initial.after first).tablePosition rest n moved

/-- At each position containing a statement, following a table through one more step
applies that statement's check to the preceding position and catalog. Proof sketch:
induct on the prefix, passing the position from one statement to the next. -/
theorem ResolveState.tablePosition_succ {initial : ResolveState} {resolved : List Resolved.Statement}
    {n : Nat} {statement : Resolved.Statement} (atStmt : resolved[n]? = some statement) (position : Nat) :
    initial.tablePosition resolved (n + 1) position = (initial.tablePosition resolved n position).bind
      (statement.keeps (initial.atPrefix resolved n).catalog) := by
  induction n generalizing initial resolved position with
  | zero =>
    cases resolved with
    | nil => simp at atStmt
    | cons first rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atStmt
      subst statement
      simp [tablePosition, atPrefix]
  | succ n ih =>
    cases resolved with
    | nil => simp at atStmt
    | cons first rest =>
      have tail : rest[n]? = some statement := by simpa using atStmt
      simp only [tablePosition, Option.bind_assoc]
      cases moved : first.keeps initial.catalog position with
      | none => rfl
      | some p => exact ih tail p

/-- If following the original table through a prefix gives a position, the database holds
that table at the reported position. A prefix whose check fails imposes no condition. -/
def ResolveState.TableAtPrefix (initial : ResolveState) (resolved : List Resolved.Statement)
    (n start : Nat) (table : Table) (database : Database) : Prop :=
  ∀ p, initial.tablePosition resolved n start = some p → database.table p = some table

/-- A table present in the database satisfies the table check at the empty prefix.
Proof sketch: the empty prefix leaves its starting position unchanged. -/
theorem ResolveState.tableAtPrefix_zero {initial : ResolveState} {resolved : List Resolved.Statement}
    {start : Nat} {database : Database} {table : Table} (present : database.table start = some table) :
    initial.TableAtPrefix resolved 0 start table database := by
  intro p check
  simp only [tablePosition, Option.some.injEq] at check
  exact check ▸ present

/-- For each statement of a resolved script and each successful execution of its step,
if the connection has the schema of the prefix and holds a tracked table wherever the
prefix check places it, the next database holds that table wherever the next prefix check
places it. Proof sketch: read the statement's resolution from the script certificate.
The prefix recurrence gives the input position for the single-statement frame. -/
theorem runScriptStep_tableAtPrefix {context : ResolveContext} {clock : Option Clock}
    {initial final : ResolveState} {resolved : List Resolved.Statement} {script : List Syntax.Statement}
    {offset index n start : Nat} {statement : Syntax.Statement} {parameters : List Value}
    {c next : Connection} {output : Output} {others : List StatementExecution} {table : Table}
    (checked : resolveFrom context offset initial script = .ok (resolved, final))
    (atStmt : script[n]? = some statement) (same : c.resolveState = initial.atPrefix resolved n)
    (tracked : initial.TableAtPrefix resolved n start table c.state.database)
    (step : runScriptStep context clock index c statement parameters = .continued output next others)
    {found : StatementExecution} (member : found ∈ (RunStep.continued output next others).executions)
    (ok : found.output.isError = false) : initial.TableAtPrefix resolved (n + 1) start table
      found.next.state.database := by
  obtain ⟨r, atR, resolution⟩ := resolveFrom_atPrefix checked atStmt
  rw [← same] at resolution
  intro p check
  rw [ResolveState.tablePosition_succ atR] at check
  obtain ⟨old, previous, moved⟩ := Option.bind_eq_some_iff.mp check
  rw [← same] at moved
  exact runScriptStep_keepsTable resolution moved (tracked old previous) step member ok

end Belay.Sqlite.Model
