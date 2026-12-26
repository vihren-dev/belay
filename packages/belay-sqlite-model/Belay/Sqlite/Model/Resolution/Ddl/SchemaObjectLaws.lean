module

public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.Drops
public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every name and schema table name: if {name}`schemaTableName?` gives a name for the name,
the name is reserved ({name}`reservedName`). Proof sketch: the name is the same name as
one of four names that begin with {lit}`sqlite_`, so its folded name is one of them. -/
theorem schemaTableName_reserved {name schema : Identifier} (found : schemaTableName? name = some schema) :
    reservedName name = true := by
  unfold schemaTableName? at found
  split at found
  · rename_i h
    simp only [Bool.or_eq_true] at h
    exact reservedName_of_schema_name (h.imp_right Or.inl)
  · split at found
    · rename_i h
      simp only [Bool.or_eq_true] at h
      exact reservedName_of_schema_name (.inr (.inr h))
    · cases found

/-- For every valid catalog, name and trigger: if
* the name is not reserved;
* the table of the trigger has a name that is not reserved;
* the catalog finds the table of the trigger ({name}`Catalog.findTable`), or
  {name}`schemaTableName?` gives a name for it;

then the catalog with the trigger appended ({name}`Catalog.createTrigger`) is valid. Proof sketch:
the table is found, because a schema table name is reserved ({name}`schemaTableName_reserved`);
the longer catalog finds it too ({name}`Catalog.findTable_append_of_some`), and
{name}`Catalog.Valid.append` ends the proof. -/
theorem Catalog.Valid.createTrigger {limits : Limits} {catalog : Catalog} {name : Identifier}
    {trigger : CatalogTrigger} (valid : catalog.Valid limits) (notReserved : reservedName name = false)
    (tableNotReserved : reservedName trigger.table = false)
    (known : (catalog.findTable trigger.table).isSome = true ∨ (schemaTableName? trigger.table).isSome = true) :
    (catalog.createTrigger name trigger).Valid limits := by
  have found : (catalog.findTable trigger.table).isSome = true := by
    rcases known with found | schema
    · exact found
    · obtain ⟨_, schema⟩ := Option.isSome_iff_exists.mp schema
      simp [schemaTableName_reserved schema] at tableNotReserved
  exact valid.appendTrigger notReserved (.inr found)

/-- For every limits, valid catalog and successful resolution of CREATE TRIGGER, the catalog after
the resolution is valid. Proof sketch: split every branch of the resolver. A prepare error and a
statement that does nothing return the catalog. The branch that appends a trigger is
{name}`Catalog.Valid.createTrigger`. -/
theorem resolveCreateTrigger_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (trigger : CatalogTrigger) (statement : Resolved.Statement)
    (valid : catalog.Valid limits)
    {target : Catalog} (ok : resolveCreateTrigger catalog name ifNotExists trigger target = .ok (statement, after)) :
    after.Valid limits := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok; done)
    | (cases ok
       by_cases temp : trigger.temporary
       · exact valid.appendTrigger (by simp_all) (.inl temp)
       · exact Catalog.Valid.createTrigger valid (by simp_all) (by simp_all) (by simp_all))

/-! The resolution laws of CREATE TRIGGER and DROP TRIGGER (ADR 0018, D5): each changes the
catalog by one {name}`Belay.Sqlite.Model.CatalogStep`, and the catalog after it is the catalog change
of its resolved statement. The script-level catalog-name uniqueness and resolver-certificate
laws use these results. -/

/-- For every successful CREATE TRIGGER resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. For an existing trigger,
{lit}`IF NOT EXISTS` removes no positions. Fresh creation appends the trigger. -/
theorem resolveCreateTrigger_step (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (trigger : CatalogTrigger) (statement : Resolved.Statement)
    {target : Catalog} (ok : resolveCreateTrigger catalog name ifNotExists trigger target = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .remove _)
    | (cases ok; exact .createTrigger _ _ _)
    | cases ok

/-- For every successful DROP TRIGGER resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. A resolved drop removes the
positions in the statement. -/
theorem resolveDropTrigger_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- For every successful resolution of CREATE TRIGGER, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: every branch returns the input catalog with a prepare
error, a drop of no positions, or the catalog of {name}`Catalog.createTrigger`. -/
theorem resolveCreateTrigger_applyCatalog (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (trigger : CatalogTrigger) (statement : Resolved.Statement)
    {target : Catalog} (ok : resolveCreateTrigger catalog name ifNotExists trigger target = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful resolution of DROP TRIGGER, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: as for CREATE TRIGGER, with {name}`Catalog.drop`. -/
theorem resolveDropTrigger_applyCatalog (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every catalog, trigger name and trigger: a resolution of CREATE TRIGGER without IF NOT EXISTS
gives a prepare error with the catalog unchanged, or the creation of exactly the written trigger at the
end of the catalog with the catalog that holds it. No body executes in either case. Proof sketch: split
the preparation checks of the resolver. -/
theorem createTrigger_resolution_cases {catalog next : Catalog} {name : Identifier}
    {trigger : CatalogTrigger} {resolved : Resolved.Statement}
    (ok : resolveCreateTrigger catalog name false trigger = .ok (resolved, next)) :
    (∃ error, resolved = .prepareError error ∧ next = catalog) ∨
      (resolved = .createTrigger catalog.length name trigger ∧ next = catalog.createTrigger name trigger) := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError, Bool.false_eq_true, ↓reduceIte] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inl ⟨_, rfl, rfl⟩)
    | (cases ok; exact .inr ⟨rfl, rfl⟩)
    | cases ok

/-! The catalog after resolving CREATE VIEW agrees with the resolved statement. -/

/-- Every successful CREATE VIEW resolution leaves exactly the catalog that its
resolved statement applies, and the statement is not transaction control.
Proof sketch: every branch is a prepare error, empty drop or fresh view append. -/
theorem resolveCreateView_applyCatalog (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (view : CatalogView) (statement : Resolved.Statement)
    {owner : Option Identifier}
    (ok : resolveCreateView catalog name ifNotExists view owner = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | cases ok

/-- For every valid catalog and successful CREATE VIEW resolution, the resulting
catalog is valid under the same limits. A prepare error preserves the input;
IF NOT EXISTS can leave it unchanged; creation appends a fresh, nonreserved name.
Proof sketch: split resolution and apply {name}`Catalog.Valid.createView` to the
only branch that appends an object. -/
theorem resolveCreateView_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    (valid : catalog.Valid limits)
    {owner : Option Identifier}
    (ok : resolveCreateView catalog name ifNotExists view owner = .ok (statement, after)) : after.Valid limits := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok; exact valid.createView name view (by assumption) (by simpa using ‹¬ reservedName name = true›))
    | cases ok


/-- For every successful CREATE VIEW resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. For an existing table or view,
{lit}`IF NOT EXISTS` removes no positions. Fresh creation appends the view. -/
theorem resolveCreateView_step (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .remove _)
    | (cases ok; exact .createView _ (by assumption))
    | cases ok

/-! Resolving SELECT or CREATE VIEW cannot produce a write from a query. -/

/-- For every successful resolution of SELECT, the resolved statement is neither CREATE TABLE AS SELECT
nor INSERT SELECT without rules ({name}`Resolved.Statement.fromQuery`).
Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of SELECT. -/
theorem resolveSelect_single (context : ResolveContext) (catalog after : Catalog)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (statement : Resolved.Statement)
    (ok : resolveSelect context catalog query subqueries = .ok (statement, after)) :
    statement.fromQuery = false := by
  unfold resolveSelect resolveSelectTraced at ok
  dsimp only [Traced.drop] at ok
  simp only [prepareError, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-- For every successful resolution of CREATE VIEW, the resolved statement is neither CREATE TABLE AS SELECT
nor INSERT SELECT without rules ({name}`Resolved.Statement.fromQuery`).
Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of CREATE VIEW. -/
theorem resolveCreateView_single (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    statement.fromQuery = false := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-! A skipped creation returns an empty list of catalog entries to drop. -/

/-- For every condition, catalog, resolution, statement and catalog after it: if the resolution
that is the no-op on the catalog when the condition holds, and the given resolution otherwise,
succeeds with the statement and the catalog after it, then

* the statement is {lit}`.drop []` and the catalog after it is {lit}`catalog.drop []`, or
* the given resolution succeeds with the same statement and catalog.

Proof sketch: split the condition. -/
theorem noOpOr_ok {kept : Bool} {catalog after : Catalog} {resolution : StatementResolution}
    {statement : Resolved.Statement}
    (ok : (if kept then .ok (.drop [], catalog.drop []) else resolution) = .ok (statement, after)) :
    (statement = .drop [] ∧ after = catalog.drop []) ∨ resolution = .ok (statement, after) := by
  split at ok
  · cases ok; exact .inl ⟨rfl, rfl⟩
  · exact .inr ok

/-! Case proofs for CREATE TABLE and CREATE INDEX distinguish a skipped creation
from a successful creation without adding proofs to statement preparation. -/

/-- For every context, catalog, CREATE TABLE and flag: if {name}`resolveCreateTableIf` succeeds with
a statement and a catalog after it, then the statement is {lit}`.drop []` with
{lit}`catalog.drop []` after it, or {name}`resolveCreateTable` succeeds with the same statement and
catalog. Proof sketch: {name}`noOpOr_ok`. -/
theorem resolveCreateTableIf_cases {context : ResolveContext} {catalog after : Catalog} {name : Identifier}
    {columns : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {options : Syntax.TableOptions} {ifNotExists : Bool} {statement : Resolved.Statement}
    {owner : Identifier}
    (ok : resolveCreateTableIf context catalog name columns constraints options ifNotExists owner = .ok (statement, after)) :
    (statement = .drop [] ∧ after = catalog.drop []) ∨
      resolveCreateTable context catalog name columns constraints options owner = .ok (statement, after) :=
  noOpOr_ok ok

/-- For every context, catalog, CREATE INDEX and flag: if {name}`resolveCreateIndexIf` succeeds with
a statement and a catalog after it, then the statement is {lit}`.drop []` with
{lit}`catalog.drop []` after it, or {name}`resolveCreateIndex` succeeds with the same statement and
catalog. Proof sketch: {name}`noOpOr_ok`. -/
theorem resolveCreateIndexIf_cases {context : ResolveContext} {catalog after : Catalog} {name : Identifier}
    {unique : Bool} {tableName : Identifier} {terms : List Syntax.OrderTerm} {filter : Option Syntax.Expr}
    {ifNotExists : Bool} {statement : Resolved.Statement}
    (ok : resolveCreateIndexIf context catalog name unique tableName terms filter ifNotExists = .ok (statement, after)) :
    (statement = .drop [] ∧ after = catalog.drop []) ∨
      resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after) :=
  noOpOr_ok ok

/-- Without the clause, CREATE TABLE resolves with {name}`resolveCreateTable`. Proof sketch: the
condition is false by definition. -/
@[simp] theorem resolveCreateTableIf_false (context : ResolveContext) (catalog : Catalog) (name : Identifier)
    (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) :
    resolveCreateTableIf context catalog name columns constraints options false =
      resolveCreateTable context catalog name columns constraints options := by rfl

/-- Without the clause, CREATE INDEX resolves with {name}`resolveCreateIndex`. Proof sketch: the
condition is false by definition. -/
@[simp] theorem resolveCreateIndexIf_false (context : ResolveContext) (catalog : Catalog) (name : Identifier)
    (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) :
    resolveCreateIndexIf context catalog name unique tableName terms filter false =
      resolveCreateIndex context catalog name unique tableName terms filter := by rfl

/-- IF NOT EXISTS skips creation exactly when the catalog keeps the named index.
Proof sketch: compute the conditional resolver. -/
theorem resolveCreateIndexIf_eq (context : ResolveContext) (catalog : Catalog) (name : Identifier) (unique : Bool)
    (tableName : Identifier) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) (flag : Bool) :
    resolveCreateIndexIf context catalog name unique tableName terms filter flag =
      if flag && createIndexKept catalog name tableName then .ok (.drop [], catalog.drop [])
      else resolveCreateIndex context catalog name unique tableName terms filter := by rfl

end Belay.Sqlite.Model
