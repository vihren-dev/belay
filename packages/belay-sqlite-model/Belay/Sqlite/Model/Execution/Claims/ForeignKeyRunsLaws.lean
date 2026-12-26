module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatements
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeySchemaLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Query.Exec
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleRowsLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatementLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatements
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import Belay.Sqlite.Model.Execution.Dispatch.MaterializeForeignKeyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyQueryLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeySchemaLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.Frame.StatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every profile, the conditional statement preservation contract holds for the
row atom under each database's selected mapping, including CREATE, ADD COLUMN and DROP.
Proof sketch: specialize the statement row-reference theorem; the condition supplies each
reached statement's input facts. -/
theorem rowReferences_statementKeeps (profile : Profile) :
    StatementKeeps (fun database => database.RowReferencesHold database.catalog.foreignKeyMapping)
      (fun _ _ _ statement database => statement.ForeignKeyRowsCondition profile database) :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds met => runStatement_rowReferences clock counters parameters statement holds met)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ holds met _ member =>
      materialized_satisfies member fun _ copy => copy.rowReferences holds met)

/-- For every profile and supplied mapping, each statement that keeps the catalog
({name}`Resolved.Statement.KeepsParentSchema`) and meets the FK row condition preserves both
schema compatibility and row truth under that mapping on success and FAIL. A schema statement
changes the catalog, so a fixed mapping does not describe its result; use
{lit}`foreignKeyAtomsSelected_statementKeeps` for those.
Proof sketch: compatibility identifies the supplied and selected comparisons; apply the
individual row and schema laws, then transport the row fact back through compatibility. -/
theorem foreignKeyAtoms_statementKeeps (profile : Profile) (mapping : ForeignKeyMapping) :
    StatementKeeps (fun database => database.ParentSchemasCompatible mapping ∧ database.RowReferencesHold mapping)
      (fun _ _ _ statement database => statement.KeepsParentSchema ∧ statement.ForeignKeyRowsCondition profile database) :=
  StatementKeeps.ofOwnRun (by
  intro clock counters parameters statement database holds condition result kept
  have schema := runStatement_parentSchemasCompatible mapping clock counters parameters statement holds.1
    condition.1 result kept
  have rows := runStatement_rowReferences clock counters parameters statement
    (holds.1.rowReferences_iff_selected.mp holds.2) condition.2 result kept
  exact ⟨schema, schema.rowReferences_iff_selected.mpr rows⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ met => False.elim met.1)

/-- For any supplied mapping, clock, counters, parameters and input satisfying both FK
atoms, a statement that keeps the catalog and meets the row condition preserves both atoms in success and partial
FAIL results. Other error carriers require nothing. Proof: apply the combined statement
contract, whose premises concern the input and allowed effects. -/
theorem runStatement_foreignKeyAtoms (profile : Profile) (mapping : ForeignKeyMapping) (clock : Int)
    (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (holds : database.ParentSchemasCompatible mapping ∧ database.RowReferencesHold mapping)
    (condition : statement.KeepsParentSchema ∧ statement.ForeignKeyRowsCondition profile database) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun result => result.ParentSchemasCompatible mapping ∧ result.RowReferencesHold mapping) :=
  foreignKeyAtoms_statementKeeps profile mapping clock counters parameters statement database holds condition _
    (StatementRun.effect_mem_effects _)

/-! Parent-schema compatibility and both atoms through the existing SQL and surface runs, for the
mapping that the catalog selects. They cover the schema statements. An open transaction requires
the fact on its saved snapshot too, because ROLLBACK can restore that database. -/

/-- For every profile, both atoms under the mapping that the catalog selects are kept by every
statement that meets {name}`Resolved.Statement.ForeignKeyAtomsCondition`, including the schema
statements. Proof sketch: specialize the statement theorem. -/
theorem foreignKeyAtomsSelected_statementKeeps (profile : Profile) :
    StatementKeeps (fun database => database.ParentSchemasCompatible database.catalog.foreignKeyMapping ∧
      database.RowReferencesHold database.catalog.foreignKeyMapping)
      (fun _ _ _ statement database => statement.ForeignKeyAtomsCondition profile database) :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds met =>
    runStatement_foreignKeyAtomsSelected _ clock counters parameters statement holds met)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ holds _ _ member =>
      materialized_satisfies member fun _ copy =>
        ⟨copy.parentSchemas holds.1, copy.rowReferences holds.2 (holds.1.createKeepsSelection _)⟩)

/-! Foreign-key pragma row generation connected to the query statement that executes it.
Preparation remains a separate condition; empty generated rows do not establish compatible
parent schemas. -/

/-- For every connection, table choice, statement index and values, the prepared foreign-key
pragma returns exactly one empty row result if and only if its generated rows are empty.
An error or model restriction never satisfies either side. Proof sketch: the no-row law above,
then the canonical query output collapses empty alternatives to one empty result. -/
theorem resolvedStepOutput_keyCheck_empty (index : Nat) (connection : Connection)
    (parameters : List Value) (table : Option Nat) :
    resolvedStepOutput none index connection parameters (keyCheckQuery table) = .rows [] ↔
      (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some [] := by
  have emptyBag : Output.bag [] = .rows [] := by
    unfold Output.bag
    rw [(Bags.Ranked.canon_eq_nil_iff _).mpr (by rw [Bags.Ranked.toBag_oneGroup, Bags.Bag.card_ofList]; rfl)]
  constructor
  · intro empty
    apply (resolvedStepOutput_keyCheck_hasNoRows
        (permits := fun _ => False) index connection parameters table).mp
    rw [empty, ← emptyBag, Output.hasNoRows_bag]
    rfl
  · intro generated
    rw [resolvedStepOutput_keyCheck_bag index connection parameters table [] generated, List.map_nil, emptyBag]

/-! The database-wide {lit}`PRAGMA foreign_key_check` as a step that continues (ADR 0017, S6). The rows of the
pragma can be empty or not: a script that runs the pragma before it commits goes on in both cases. The
step is a read-only query, so it changes nothing. -/

/-- For every list without repeats and every function that gives nothing at the positions other than one: the
function gives at most one item over the list. Proof sketch: induction on the list; the first position gives the
only item or nothing, and the rest of the list does not repeat the position. -/
theorem filterMap_length_le_one (only : Nat) (items : Nat → Option (List (List Value))) :
    ∀ positions : List Nat, positions.Nodup → (∀ position ∈ positions, position ≠ only → items position = none) →
      (positions.filterMap items).length ≤ 1
  | [], _, _ => by simp
  | position :: rest, nodup, quiet => by
    by_cases same : position = only
    · subst same
      have none : rest.filterMap items = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro other member
        exact quiet other (List.mem_cons_of_mem _ member) (fun equal => (List.nodup_cons.mp nodup).1 (equal ▸ member))
      cases found : items position <;> simp [found, none]
    · rw [List.filterMap_cons, quiet position (List.mem_cons_self ..) same]
      exact filterMap_length_le_one only items rest (List.nodup_cons.mp nodup).2
        (fun other member => quiet other (List.mem_cons_of_mem _ member))

/-- For every database in which every table other than the one at a position gives no row of
{lit}`PRAGMA foreign_key_check` ({name}`Database.keyCheckRows`), whatever the rows of the other tables are, the
pragma of every table gives rows: the model generates them. In plain words, if at most one table has a foreign
key, the model can answer the foreign-key check of the database. Proof sketch: the tables that give rows are
among the one at the position, so the model does not meet the case of two tables
({name}`Database.foreignKeyCheckRows`). -/
theorem Database.foreignKeyCheckRows_isSome (database : Database) (only : Nat)
    (quiet : ∀ position table, position ≠ only → database.table position = some table →
      database.keyCheckRows position table = []) :
    ∃ rows, (Resolved.PragmaRows.foreignKeyCheck none).rowsOn database = some rows := by
  apply Database.foreignKeyCheckRows_some_of_blocks_bound
  rw [Database.blocks_eq]
  refine filterMap_length_le_one only _ _ (by simpa [Database.checkPositions_eq] using List.nodup_range) ?_
  intro position _ other
  cases present : database.table position with
  | none => rfl
  | some table => simp only [Option.bind_some, quiet position table other present]

end Belay.Sqlite.Model
