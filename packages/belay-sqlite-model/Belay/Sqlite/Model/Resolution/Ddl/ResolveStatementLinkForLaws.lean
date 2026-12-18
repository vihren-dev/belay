module

public import Belay.Sqlite.Model.Resolution.Ddl.Drops
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
public import Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ViewDefinitions
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ResolveState
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyResolution
public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
public import Belay.Sqlite.Model.Resolution.Write.WithWrite
import Belay.Sqlite.Model.Catalog.CatalogStepLaws
import Belay.Sqlite.Model.Catalog.DropClosedLaws
import Belay.Sqlite.Model.Catalog.StoredPositionLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnValidLaws
import Belay.Sqlite.Model.Resolution.Ddl.DropTableLaws
import Belay.Sqlite.Model.Resolution.Ddl.DropValidLaws
import all Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
import all Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ViewDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.ResolveState
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyResolution
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import all Belay.Sqlite.Model.Resolution.Write.WithWrite

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

variable (rewriteOk : Catalog → Catalog → Prop)

/-- Every successful CREATE VIEW resolution meets the statement's schema link.
The fresh view appends at the end. A prepare error requires nothing, and IF NOT EXISTS removes
no positions. Proof sketch: split the resolver and use {name}`Catalog.DropClosed.nil`
for an empty drop. -/
theorem resolveCreateView_schemaLinkFor (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | cases ok

/-- For every successful resolution of ALTER TABLE ADD COLUMN, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error, or the ADD COLUMN of a column whose strict default fits
({name}`resolveAddColumn_strictDefaultFits`).
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. -/
theorem resolveAddColumn_schemaLinkFor (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    (ok : resolveAddColumn context catalog enforced tableName definition = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveAddColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at ok
       obtain ⟨rfl, _⟩ := ok
       refine ⟨?_, ?_⟩
       · rw [Catalog.tableAt_of_findTable (by assumption)]
         rfl
       show strictDefaultFits _ = true
       rw [strictDefaultFits_with]
       simpa using (by assumption : ¬(!strictDefaultFits _) = true))

/-- For every valid catalog and successful resolution of DROP TABLE, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a table meets
{name}`Catalog.DropClosed.table`. -/
theorem resolveDropTable_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok; exact Catalog.DropClosed.table valid (by assumption))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP INDEX, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of an index meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropIndex_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, index, atPosition, entry⟩ := Catalog.findIndex_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP TRIGGER, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a trigger meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropTrigger_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findTrigger_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | (cases ok; done)

/-- For every statement, rules and catalog: the write with the rules ({name}`Resolved.Statement.withRules`)
meets {name}`Resolved.Statement.SchemaLinkFor` on the catalog when the statement does. Proof sketch: the rules
change no position of a drop, and no other field that the link reads. -/
theorem Resolved.Statement.schemaLinkFor_withRules {catalog : Catalog} {statement : Resolved.Statement}
    (rules : Resolved.WriteRules) (link : statement.SchemaLinkFor rewriteOk catalog) : (statement.withRules rules).SchemaLinkFor rewriteOk catalog := by
  cases statement <;> exact link

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`: if every statement
of the resolution meets {name}`Resolved.Statement.SchemaLinkFor` on the catalog of the state, so does the
resolved statement of the result. Proof sketch: unfold the definition; each branch gives a prepare error,
the statement, or the statement with rules ({name}`Resolved.Statement.schemaLinkFor_withRules`). -/
theorem ResolveState.withWrite_schemaLinkFor {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    (ok : state.withWrite context result = .ok (resolved, next))
    (each : ∀ statement catalog, result = .ok (statement, catalog) → statement.SchemaLinkFor rewriteOk state.catalog) :
    resolved.SchemaLinkFor rewriteOk state.catalog := by
  unfold ResolveState.withWrite ResolveState.withCatalog at ok
  rcases result with _ | ⟨statement, catalog⟩
  · cases ok
  · simp only [Except.map, bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; trivial)
      | (cases ok; exact each _ _ rfl)
      | (cases ok; exact Resolved.Statement.schemaLinkFor_withRules rewriteOk _ (each _ _ rfl))
      | cases ok

/-- Every DROP VIEW resolution from a valid catalog meets the resolved
statement's schema link. Proof sketch: errors are trivial; a found view is a
non-table position for {name}`Catalog.DropClosed.single`, and IF EXISTS can drop nothing. -/
theorem resolveDropView_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropView catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findView_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | cases ok

end Belay.Sqlite.Model
