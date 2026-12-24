module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.QueryBody
public import Belay.Sqlite.Model.Resolution.Write.Assignments
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
public import Belay.Sqlite.Model.Resolution.Write.RowWrites
public import Belay.Sqlite.Model.Resolution.Write.TriggerClosure
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.OperandLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.StatementAttr
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import all Belay.Sqlite.Model.Resolution.Select.SourceExpansion
import all Belay.Sqlite.Model.Resolution.Select.Subqueries
import all Belay.Sqlite.Model.Resolution.Write.Assignments
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries
import all Belay.Sqlite.Model.Resolution.Write.RowWrites
import all Belay.Sqlite.Model.Resolution.Write.TriggerClosure
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws

public section

set_option doc.verso true

/-! The resolution of the backfill of an appended column (ADR 0017, S6): {lit}`UPDATE t SET c = e` on
a table whose catalog entry already holds the appended column {lit}`c`. The premise on the catalog
concerns the table after ADD COLUMN, because the model resolves the UPDATE against that catalog. -/

namespace Belay.Sqlite.Model

/-- The scope in which the backfill {lit}`UPDATE t SET c = e` resolves the value {lit}`e`: the one table
at its catalog position, with the columns of the table before the appended column {lit}`c` and then
{lit}`c`. It has the table's name and no alias, and sees the rowid of a table that has one. -/
abbrev backfillScope (position : Nat) (tableName : Identifier) (table : CatalogTable) (column : CatalogColumn) : Scope :=
  Scope.singleAt (some position) tableName (table.columns ++ [column]) (!table.withoutRowid) false

/-- For every catalog that finds the table with the appended column, every written value that resolves in the
scope of that table, and every successful resolution of {lit}`UPDATE t SET name = value` with no target alias or filter:
the resolution is the plain UPDATE at the position of the table that assigns the appended column the
resolved value ({name}`assignedExpression`), and it leaves the catalog unchanged. The name must resolve to
the appended column, and that column must have no generated expression. A restriction outcome does not
satisfy the resolution premise. The value can be any expression that resolves: a function of one column,
a concatenation, a sum, a constant. Proof sketch: identify the target position and the resolved operand;
the remaining checks either refuse resolution or leave this assignment unchanged. -/
theorem backfillUpdate_resolution {context : ResolveContext} {catalog : Catalog}
    {tableName name : Identifier} {value : Syntax.Expr} {position : Nat} {table : CatalogTable}
    {column : CatalogColumn} {derived : Resolved.Expr} {affinity : Option Affinity}
    {resolved : Resolved.Statement} {next : Catalog}
    (found : catalog.findTable tableName = some (position, { table with columns := table.columns ++ [column] }))
    (added : columnPosition (table.columns ++ [column]) name = some table.columns.length)
    (newPlain : column.generated = none)
    (operand : resolveOperand context.profile.dqsDml
      (backfillScope position tableName table column) {} true value =
        .ok (derived, affinity))
    (ok : resolveUpdate context catalog tableName none [(name, value)] none [] [] {} = .ok (resolved, next)) :
    resolved = .update position [(table.columns.length, assignedExpression
      (backfillScope position tableName table column)
      table.columns.length value derived)] none [] [] none ∧ next = catalog := by
  have generated : ((table.columns ++ [column])[table.columns.length]?.bind (·.generated)).isSome = false := by
    rw [List.getElem?_append_right (Nat.le_refl table.columns.length), Nat.sub_self]
    simp [newPlain]
  have assignment (keys : List Nat) (failure : Identifier → ValueIssue) (rowid : Option (Option Nat))
      (item : Nat) : (resolveAssignmentTraced context.profile.dqsDml
        (backfillScope position tableName table column)
        {} keys failure rowid item [] (name, value)).drop =
      if mentionsColumn (backfillScope position tableName table column)
          value && keys.contains table.columns.length then .error (.restriction [item, 1] .rowDependentKey)
      else if !mentionsColumn (Scope.singleAt (some position) tableName (table.columns ++ [column])
          (!table.withoutRowid) false) value && !derived.readsClock && !derived.readsRunValue &&
          derived.mayFailOn (.plain 0) [] then .error (.restriction [item, 1] .constantFunctionError)
      else .ok (table.columns.length, assignedExpression
        (backfillScope position tableName table column)
        table.columns.length value derived) := by
    simp only [resolveAssignmentTraced, traced_drop, resolveOperandTraced_drop, assignedPosition, List.append_nil,
      operand, Except.mapError, bind, Scope.columns_singleAt, added, generated, Bool.false_eq_true,
      ↓reduceIte]
  by_cases mentions : mentionsColumn (Scope.singleAt (some position) tableName (table.columns ++ [column])
      (!table.withoutRowid) false) value = true <;>
  by_cases fails : (!derived.readsClock && !derived.readsRunValue &&
      Resolved.Expr.mayFailOn (Resolved.EvalContext.plain 0) [] derived) = true <;>
  cases keyed : ((catalog.uniqueKeys position
      { table with columns := table.columns ++ [column] }).flatMap
        (·.reads (table.columns ++ [column]).length)).contains table.columns.length <;>
    simp only [resolveUpdate, resolveUpdateTraced, writtenScope, ReadEnvironment.targetScope, Option.isSome_none, traced_drop, found,
      Option.map_none, Option.getD_none, resolveAll, resolveAllFrom, assignment, mentions, fails, keyed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, resolveReturningTraced, resolveWriteFilterTraced, Except.map, List.any_nil,
      issueResolution, restrict] at ok <;>
  (repeat' split at ok) <;>
  first
    | (cases ok; exact ⟨rfl, rfl⟩)
    | cases ok

/-! The resolution of the whole statement that backfills an appended column (ADR 0017, S6). The
statement is {lit}`UPDATE t SET c = e` with no filter, no RETURNING clause and no subquery. With foreign
keys and recursive triggers off, and no trigger that the exact UPDATE event fires, it resolves to the plain
UPDATE and carries no foreign-key or trigger plan. The trigger premise concerns the catalog after ADD
COLUMN, because the UPDATE OF names of a trigger can become meaningful at that point. -/

/-- For every context, catalog, table position, width of the table with the appended column, assigned
expression and update that fires no trigger in the catalog: the backfill UPDATE has no resolved trigger
programs when both foreign keys and recursive triggers are off. The premise checks the trigger selection,
including UPDATE OF names, and not the trigger conditions or the final row contents. The expression does
not matter, because trigger selection reads only the written column. Proof sketch: the initial request has
no fired program and no generated request, so its existing bounded closure ends with an empty list. -/
theorem backfill_programs_empty (context : ResolveContext) (catalog : Catalog)
    (position width : Nat) (assigned : Resolved.Expr)
    (noneFiring : catalog.triggersFiring { table := position, event := .update (some [width]) } = []) :
    triggerPrograms context catalog false false
      (.update position [(width, assigned)] none [] [] none) = .ok (.ok []) := by
  have positive : 0 < closureFuel catalog := by unfold closureFuel; omega
  obtain ⟨fuel, equal⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  unfold triggerPrograms
  simp only [triggerFuel]
  rw [show closureFuel catalog = fuel + 1 from equal]
  cases fuel <;>
    simp [Resolved.Statement.fireRequest, Resolved.Statement.updatesOnConflict,
      triggerClosure, FireRequest.environment, Catalog.firedTriggers, noneFiring, orderedPrograms,
      FireRequest.followUps, FireRequest.replaceRequests, pure, Except.pure, bind, Except.bind]

/-- For every state, position, width and assigned expression, with both settings off and no trigger firing
for the backfill event, the write-state wrapper keeps the plain UPDATE form and only carries its catalog.
It adds no foreign-key or trigger plan. A plain UPDATE never reads a counter in a write that runs no other
rows. Proof sketch: the checked empty program list and the absent foreign-key checks select the plain
branch of the wrapper. -/
theorem withWrite_backfill (context : ResolveContext) (state : ResolveState)
    (position width : Nat) (assigned : Resolved.Expr) (foreign : state.foreignKeys = false)
    (recursive : state.recursiveTriggers = false)
    (noneFiring : state.catalog.triggersFiring { table := position, event := .update (some [width]) } = []) :
    state.withWrite context (.ok (.update position [(width, assigned)] none [] [] none, state.catalog)) =
      .ok (.update position [(width, assigned)] none [] [] none, state) := by
  simp only [ResolveState.withWrite, ResolveState.withCatalog, Except.map, bind, Except.bind,
    pure, Except.pure, foreign, recursive, Bool.false_eq_true, ↓reduceIte,
    backfill_programs_empty context state.catalog position width assigned noneFiring]
  have noRead : (Resolved.Statement.update position [(width, assigned)] none [] [] none).readsCounterInWrite
      false = false := by
    simp [Resolved.Statement.readsCounterInWrite]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, noRead, ↓reduceIte, Bool.false_eq_true]
  cases state
  cases foreign
  cases recursive
  rfl

/-- For every state whose catalog finds the table with the appended column, every written value that
resolves in the scope of that table, and every successful statement resolution of
{lit}`UPDATE t SET name = value` with no target alias, filter, RETURNING clause or subquery: the statement is the plain
UPDATE of the appended column with the resolved value ({name}`assignedExpression`), and the resolution
state is unchanged. The name must resolve to the appended column, that column must have no generated
expression, both settings are off, and the exact UPDATE event fires no trigger in this extended catalog.
Restriction outcomes do not satisfy the premise. Proof sketch: the empty subquery list leaves ordinary
UPDATE resolution ({name}`backfillUpdate_resolution`) under the write wrapper ({name}`withWrite_backfill`). -/
theorem backfill_resolution {context : ResolveContext} {state after : ResolveState}
    {tableName name : Identifier} {value : Syntax.Expr} {position : Nat} {table : CatalogTable}
    {column : CatalogColumn} {derived : Resolved.Expr} {affinity : Option Affinity}
    {resolved : Resolved.Statement}
    (found : state.catalog.findTable tableName = some (position, { table with columns := table.columns ++ [column] }))
    (added : columnPosition (table.columns ++ [column]) name = some table.columns.length)
    (newPlain : column.generated = none)
    (operand : resolveOperand context.profile.dqsDml
      (backfillScope position tableName table column) {} true value =
        .ok (derived, affinity))
    (foreign : state.foreignKeys = false) (recursive : state.recursiveTriggers = false)
    (noneFiring : state.catalog.triggersFiring
      { table := position, event := .update (some [table.columns.length]) } = [])
    (ok : resolveStatement context state (.update tableName [(name, value)] none [] []) = .ok (resolved, after)) :
    resolved = .update position [(table.columns.length, assignedExpression
      (backfillScope position tableName table column)
      table.columns.length value derived)] none [] [] none ∧ after = state := by
  have bare : resolveStatement context state (.update tableName [(name, value)] none [] []) =
      state.withWrite context (resolveUpdate context state.catalog tableName none [(name, value)] none [] [] {}) := by
    have notView := Catalog.findView_none_of_table found
    have noCopies : querySourceCopiesNeeded state.catalog commonTablePlaceholder [] = false := by
      simp [querySourceCopiesNeeded, Syntax.TableReference.namesStoredView, commonTablePlaceholder]
    simp only [statement_arms, resolveCommonTableWrite_arm, Bool.not_false, ↓reduceIte,
      resolveWriteSubqueries_arm, found, Option.map_some, Option.getD_some, notView, Option.isSome_none,
      Bool.false_eq_true, noCopies, List.map_cons, List.map_nil, Syntax.Expr.reindex_id, Option.map_none]
    rfl
  rw [bare] at ok
  cases body : resolveUpdate context state.catalog tableName none [(name, value)] none [] [] {} with
  | error issue => simp [body, ResolveState.withWrite, ResolveState.withCatalog, Except.map, bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨bodyStatement, bodyCatalog⟩ := pair
    obtain ⟨rfl, rfl⟩ := backfillUpdate_resolution found added newPlain operand body
    rw [body, withWrite_backfill context state position table.columns.length _ foreign recursive noneFiring] at ok
    cases ok
    exact ⟨rfl, rfl⟩

/-! The expressions read by query statements. -/

namespace Resolved

/-- A query statement lists the expressions of the outer query first, followed by
those of each subquery in order. With no subqueries only the outer list remains.
Proof sketch: unfold the query case of {name}`Statement.clockExpressions`. -/
theorem Statement.clockExpressions_query (query : Query) (subqueries : List Query) :
    (Statement.query query subqueries).clockExpressions =
      query.expressions ++ subqueries.flatMap Query.expressions := by
  rfl

/-- A stored value has no expression to evaluate. Proof sketch: use the value case. -/
theorem Cell.expression?_value (value : Value) : (Cell.value value).expression? = none := by rfl

/-- A statement reads no counters if no expression observes any counter.
Proof sketch: the filter rejects every candidate kind. -/
theorem Statement.counterReads_nil {statement : Statement}
    (free : ∀ expression ∈ statement.clockExpressions, ∀ kind,
      expression.any (Expr.readsCounterHere kind) = false) : statement.counterReads = [] := by
  unfold Statement.counterReads
  simp only [List.filter_eq_nil_iff, List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro kind _ expression member
  simp [free expression member kind]

/-- Neither form of a schema definition evaluates an expression that reads counters.
Proof sketch: both expression lists are empty. -/
theorem Statement.counterReads_definition {statement : Statement} (definition : statement.kind = .definition) :
    statement.counterReads = [] := by
  apply Statement.counterReads_nil
  rcases Statement.definition_cases definition with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp [Statement.clockExpressions]

/-- A preparation failure runs no expressions. Proof sketch: compute this statement arm. -/
theorem Statement.clockExpressions_prepareError (error : PrepareError) :
    (Statement.prepareError error).clockExpressions = [] := by rfl

/-- Preparation fails before any counter read. Proof sketch: there are no expressions to inspect. -/
theorem Statement.counterReads_prepareError (error : PrepareError) :
    (Statement.prepareError error).counterReads = [] := by
  apply Statement.counterReads_nil
  simp [Statement.clockExpressions_prepareError]

/-- CREATE TABLE evaluates no clock expressions. Proof sketch: compute the definition arm. -/
theorem Statement.clockExpressions_createTable (position : Nat) (name : Identifier) (table : CatalogTable) :
    (Statement.createTable position name table).clockExpressions = [] := by rfl

/-- CREATE INDEX evaluates no clock expressions. Proof sketch: compute the definition arm. -/
theorem Statement.clockExpressions_createIndex (position : Nat) (name : Identifier) (index : CatalogIndex) :
    (Statement.createIndex position name index).clockExpressions = [] := by rfl

/-- CREATE VIEW evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_createView :
    ∀ pos name view , (Statement.createView pos name view).clockExpressions = [] := by intros; rfl

/-- CREATE TRIGGER evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_createTrigger :
    ∀ pos name trigger , (Statement.createTrigger pos name trigger).clockExpressions = [] := by intros; rfl

/-- ADD COLUMN evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_addColumn :
    ∀ target column refuses , (Statement.addColumn target column refuses).clockExpressions = [] := by intros; rfl

/-- DROP without write rules evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_drop :
    ∀ positions , (Statement.drop positions none).clockExpressions = [] := by intros; rfl

/-- A catalog rewrite evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_rewrite :
    ∀ renamed , (Statement.rewrite renamed).clockExpressions = [] := by intros; rfl

/-- DROP COLUMN evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_dropColumn :
    ∀ target col stored , (Statement.dropColumn target col stored).clockExpressions = [] := by intros; rfl

/-- BEGIN evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_begin :
    Statement.begin.clockExpressions = [] := by rfl

/-- COMMIT evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_commit :
    Statement.commit.clockExpressions = [] := by rfl

/-- ROLLBACK evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_rollback :
    Statement.rollback.clockExpressions = [] := by rfl

/-- A settings change evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_setting :
    ∀ setting on , (Statement.setting setting on).clockExpressions = [] := by intros; rfl

/-- Copying source cells without conflicts, RETURNING or triggers reads only query expressions.
Proof sketch: mapped source cells have no independent expressions. -/
theorem Statement.clockExpressions_copy (target : Nat) (positions : List Nat) (q : Query) :
    (Statement.insertSelect target (positions.map SourceCell.source) q [] [] none [] none).clockExpressions =
      q.expressions := by
  simp [Statement.clockExpressions, List.filterMap_map, SourceCell.expression?, WriteRules.expressions,
    Function.comp_def]

end Resolved

end Belay.Sqlite.Model
