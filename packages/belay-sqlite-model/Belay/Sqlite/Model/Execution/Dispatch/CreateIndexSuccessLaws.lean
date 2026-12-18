module

public import Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CreateIndexConditions
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Catalog.CatalogStepLaws
import Belay.Sqlite.Model.Catalog.StoredPositionLaws
import Belay.Sqlite.Model.Catalog.UniqueKeyLaws
import Belay.Sqlite.Model.Mutation.Ddl.CreateIndexConditionsLaws
import Belay.Sqlite.Model.Resolution.Ddl.ConditionalCreationLaws
import Belay.Sqlite.Model.Resolution.Ddl.CreateNameLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaStatementArmsLaws
import Belay.Sqlite.Model.Resolution.Scope.ResolveStateLaws
import all Belay.Sqlite.Model.Execution.Claims.PrepareErrorOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementClock
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every connection whose row lists align with its catalog, and every index whose table
exists, creating the index at the end of the catalog gives error 19 exactly when a unique
key has conflicting rows; otherwise it gives done with zero changes. The clock, statement
index, bound values, transaction snapshot and connection counters do not change this output.
Proof sketch: CREATE INDEX is ready and reads no clock or counter; its execution checks
exactly the key condition, and the output follows the resulting transition. -/
theorem resolvedStepOutput_createIndex (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) (name : Identifier) (key : CatalogIndex) (table : Table)
    (aligned : connection.state.database.rows.length = connection.state.database.catalog.length)
    (found : connection.state.database.table key.table = some table) :
    resolvedStepOutput clock index connection parameters
      (.createIndex connection.state.database.catalog.length name key) =
      if key.unique && !LiteralData.uniqueRows key.uniqueKey table.rows then .error 19 else .done 0 := by
  have known : connection.state.counters.firstUnknown
      (Resolved.Statement.createIndex connection.state.database.catalog.length name key).counterReads = none := by
    rw [Resolved.Statement.counterReads_nil (by simp [Resolved.Statement.clockExpressions_createIndex]), Counters.firstUnknown_nil]
  simp only [resolvedStepOutput, statementClock, Resolved.Statement.readsClock,
    Resolved.Statement.clockExpressions_createIndex, List.any_nil, Bool.false_eq_true, ite_false, known]
  simp only [SqlState.statementRun, runStatement, known, Option.isNone_none, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [step, beq_self_eq_true, aligned, Bool.and_self, ite_true, found]
  split
  · simp [Output.ofStep, advanceRun, advanceWith, SqlState.publish, SqlTransition.counted,
      haltError_failed, ExecutionError.primaryCode]
  · simp [Output.ofStep, advanceRun, advanceWith, SqlState.publish, SqlTransition.counted,
      haltError, statementOutput, Resolved.Statement.returnsRows]

/-- A prepare error gives the same error output with any optional clock.
Proof sketch: the clock guard selects zero because a prepare error reads no expressions.
The step then returns the primary error code. -/
private theorem prepareOutput_clock (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) (error : PrepareError) :
    resolvedStepOutput clock index connection parameters (.prepareError error) =
      .error (ExecutionError.prepare error).primaryCode := by
  have clockFree : resolvedStepOutput clock index connection parameters (.prepareError error) =
      resolvedStepOutput none index connection parameters (.prepareError error) := by
    simp [resolvedStepOutput, statementClock, Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_prepareError]
  rw [clockFree, resolvedStepOutput_prepareError]

/-- For every clock, statement index, connection and bound values, the statement that does
nothing ({lit}`.drop []`, the no-op of a CREATE statement with {lit}`IF NOT EXISTS`) outputs
done with zero changes. Proof sketch: it reads no clock or counter, and its execution
drops no object. -/
theorem resolvedStepOutput_drop_nil (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) :
    resolvedStepOutput clock index connection parameters (.drop []) = .done 0 := by
  have reads : (Resolved.Statement.drop []).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_drop]
  simp [resolvedStepOutput, statementClock, Resolved.Statement.readsClock,
    Resolved.Statement.clockExpressions_drop, reads, SqlState.statementRun, runStatement, step,
    Output.ofStep, advanceRun, advanceWith, SqlState.publish, SqlTransition.counted, statementOutput,
    Resolved.Statement.returnsRows, StatementRun.withKeys,
    Counters.firstUnknown_nil, haltError]

/-- For every connection whose row lists align with its catalog, clock, statement index and
bound values, CREATE INDEX without {lit}`IF NOT EXISTS` gives neither an error nor an ending
output exactly when {name}`CreateIndexConditions` holds. Proof sketch: split the table and
name lookups and the two expression resolvers; only their successful branch creates an
index, whose output is given by {name}`resolvedStepOutput_createIndex`. -/
private theorem runScriptStep_createIndex_plain_ok_iff (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (connection : Connection) (parameters : List Value) (name tableName : Identifier)
    (unique : Bool) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr)
    (aligned : connection.state.database.rows.length = connection.state.database.catalog.length) :
    let output := (runScriptStep context clock index connection (.createIndex name unique tableName terms filter) parameters).output
    output.isError = false ∧ output.endsRun = false ↔
      CreateIndexConditions context connection.state.database name unique tableName terms filter := by
  dsimp only
  rw [runScriptStep_output]
  rw [createIndexConditions_iff]
  cases found : connection.state.database.catalog.findTable tableName with
  | none =>
    cases view : (connection.state.database.catalog.findView tableName).isSome <;>
      simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found, view,
        prepareError_eq, ResolveState.withCatalog_eq, Except.map, prepareOutput_clock, Output.isError, Output.endsRun]
  | some pair =>
    rcases pair with ⟨position, table⟩
    simp only [Option.some.injEq, Prod.mk.injEq, and_assoc, exists_and_left]
    by_cases tableReserved : reservedName tableName = true
    · simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found, tableReserved,
        prepareError_eq, ResolveState.withCatalog_eq, Except.map, prepareOutput_clock, Output.isError]
    have tableFree : reservedName tableName = false := Bool.eq_false_iff.mpr tableReserved
    by_cases nameReserved : reservedName name = true
    · simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found, tableFree, nameReserved,
        prepareError_eq, ResolveState.withCatalog_eq, Except.map, prepareOutput_clock, Output.isError]
    have nameFree : reservedName name = false := Bool.eq_false_iff.mpr nameReserved
    cases named : connection.state.database.catalog.find name with
    | some pair =>
      rcases pair with ⟨target, objectName, objectEntry⟩
      cases objectEntry with
      | trigger trigger =>
        have := Catalog.find_not_trigger _ _ _ _ named
        simp [CatalogObject.isTrigger_eq] at this
      | table shape | view view | index key =>
        simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found, tableFree, nameFree,
          named, prepareError_eq, ResolveState.withCatalog_eq, Except.map, prepareOutput_clock, Output.isError]
    | none =>
      simp only [tableFree, nameFree, true_and]
      cases keys : indexKeys context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid)
          table.columns terms with
      | error issue =>
        cases issue <;> simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found,
          tableFree, nameFree, named, keys, issueResolution_eq, prepareError_eq,
          ResolveState.withCatalog_eq, Except.map, prepareOutput_clock, Output.isError, Output.endsRun]
      | ok keyTerms =>
        cases filters : indexFilter context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) filter with
        | error issue =>
          cases issue <;> simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found,
            tableFree, nameFree, named, keys, filters, issueResolution_eq, prepareError_eq,
            ResolveState.withCatalog_eq, Except.map, prepareOutput_clock, Output.isError, Output.endsRun]
        | ok resolvedFilter =>
          simp [resolveStatement_createIndex, resolveCreateIndexIf_false, resolveCreateIndex_eq, Connection.resolveState, found, tableFree, nameFree,
            named, keys, filters, ResolveState.withCatalog_eq, Except.map, resolvedStepOutput_createIndex clock index connection parameters name
              { table := position, keys := keyTerms, unique, filter := resolvedFilter,
                exactNames := indexSpelledAsDeclared table.columns terms filter }
              { shape := table, rows := connection.state.database.rows.getD position [] } aligned
              (connection.state.database.table_of_findTable tableName position table found),
            Output.isError, Output.endsRun]
          cases unique <;>
            cases checked : LiteralData.uniqueRows
              ({ table := position, keys := keyTerms, unique := false, filter := resolvedFilter } : CatalogIndex).uniqueKey
              (connection.state.database.rows.getD position []) <;>
            simp_all [CatalogIndex.uniqueKey_eq]

/-- For every connection whose row lists align with its catalog, clock, statement index, bound
values and flag {lit}`ifNotExists`, CREATE INDEX gives neither an error nor an ending output
exactly when one of these holds:

* the flag is true and the statement is a no-op ({name}`createIndexKept`: the table exists,
  no name is reserved, and an index has the name);
* {name}`CreateIndexConditions` holds.

Both prepare errors and model restrictions fail this success test. Without the clause
({lean}`false`) only the second item can hold. Proof sketch: the no-op resolves to
{lit}`.drop []`, whose output {name}`resolvedStepOutput_drop_nil` gives; otherwise the
statement resolves as without the clause. -/
theorem runScriptStep_createIndex_ok_iff (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : Connection) (parameters : List Value) (name tableName : Identifier)
    (unique : Bool) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) (ifNotExists : Bool)
    (aligned : connection.state.database.rows.length = connection.state.database.catalog.length) :
    let output := (runScriptStep context clock index connection
      (.createIndex name unique tableName terms filter ifNotExists) parameters).output
    output.isError = false ∧ output.endsRun = false ↔
      (ifNotExists = true ∧ createIndexKept connection.state.database.catalog name tableName = true) ∨
        CreateIndexConditions context connection.state.database name unique tableName terms filter := by
  dsimp only
  by_cases noOp : ifNotExists = true ∧ createIndexKept connection.state.database.catalog name tableName = true
  · obtain ⟨rfl, kept⟩ := noOp
    rw [runScriptStep_output]
    simp [resolveStatement_createIndex, resolveCreateIndexIf_eq, Connection.resolveState, kept, ResolveState.withCatalog_eq,
      Except.map, resolvedStepOutput_drop_nil,
      Output.isError, Output.endsRun]
  · have plain : resolveStatement context connection.resolveState (.createIndex name unique tableName terms filter ifNotExists) =
        resolveStatement context connection.resolveState (.createIndex name unique tableName terms filter) := by
      have off : (ifNotExists && createIndexKept connection.state.database.catalog name tableName) = false := by
        cases ifNotExists <;> simp_all
      simp only [resolveStatement_createIndex, resolveCreateIndexIf_eq, Connection.resolveState] at off ⊢
      simp [off]
    rw [runScriptStep_output, plain, ← runScriptStep_output]
    simpa only [noOp, false_or] using
      runScriptStep_createIndex_plain_ok_iff context clock index connection parameters name tableName unique terms filter aligned
end Belay.Sqlite.Model
