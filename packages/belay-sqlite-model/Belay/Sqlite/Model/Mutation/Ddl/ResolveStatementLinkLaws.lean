module

import Belay.Sqlite.Model.Catalog.DropClosedLaws -- shake: keep (Verso references)
import Belay.Sqlite.Model.Resolution.Ddl.DropTableLaws -- shake: keep (Verso reference)
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnValidLaws -- shake: keep (Verso reference)
public import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFormsLaws
public import Belay.Sqlite.Model.Resolution.Ddl.Drops
public import Belay.Sqlite.Model.Resolution.Ddl.ViewDefinitions
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyResolution
public import Belay.Sqlite.Model.Resolution.Write.WithWrite
import Belay.Sqlite.Model.Resolution.Ddl.ResolveStatementLinkForLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFormsLaws

public section

set_option doc.verso true

/-! Leaf schema-link facts and their transport through write rules.
ADD COLUMN requires a strict default that fits; DROP requires closure of its positions.
Each leaf keeps its own catalog-validity premises. -/

namespace Belay.Sqlite.Model

/-- Every successful CREATE VIEW resolution meets the statement's schema link.
The fresh view appends at the end. A prepare error requires nothing, and IF NOT EXISTS removes
no positions. Proof sketch: split the resolver and use {name}`Catalog.DropClosed.nil`
for an empty drop. -/
theorem resolveCreateView_schemaLink (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveCreateView_schemaLinkFor (fun before after => before.sameOutline after = true)
    catalog after name ifNotExists view statement ok

/-- For every successful resolution of ALTER TABLE ADD COLUMN, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error, or the ADD COLUMN of a column whose strict default fits
({name}`resolveAddColumn_strictDefaultFits`).
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. -/
theorem resolveAddColumn_schemaLink (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    (ok : resolveAddColumn context catalog enforced tableName definition = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveAddColumn_schemaLinkFor (fun before after => before.sameOutline after = true)
    context enforced catalog after tableName definition statement ok

/-- For every valid catalog and successful resolution of DROP TABLE, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a table meets
{name}`Catalog.DropClosed.table`. -/
theorem resolveDropTable_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropTable_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-- For every valid catalog and successful resolution of DROP INDEX, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of an index meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropIndex_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropIndex_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-- For every valid catalog and successful resolution of DROP TRIGGER, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a trigger meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropTrigger_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropTrigger_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-- For every statement, rules and catalog: the write with the rules ({name}`Resolved.Statement.withRules`)
meets {name}`Resolved.Statement.SchemaLink` on the catalog when the statement does. Proof sketch: the rules
change no position of a drop, and no other field that the link reads. -/
theorem Resolved.Statement.schemaLink_withRules {catalog : Catalog} {statement : Resolved.Statement}
    (rules : Resolved.WriteRules) (link : statement.SchemaLink catalog) : (statement.withRules rules).SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at link ⊢
  exact Resolved.Statement.schemaLinkFor_withRules (fun before after => before.sameOutline after = true)
    rules link

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`: if every statement
of the resolution meets {name}`Resolved.Statement.SchemaLink` on the catalog of the state, so does the
resolved statement of the result. Proof sketch: unfold the definition; each branch gives a prepare error,
the statement, or the statement with rules ({name}`Resolved.Statement.schemaLink_withRules`). -/
theorem ResolveState.withWrite_schemaLink {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    (ok : state.withWrite context result = .ok (resolved, next))
    (each : ∀ statement catalog, result = .ok (statement, catalog) → statement.SchemaLink state.catalog) :
    resolved.SchemaLink state.catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at each ⊢
  exact ResolveState.withWrite_schemaLinkFor (fun before after => before.sameOutline after = true)
    ok each

/-- Every DROP VIEW resolution from a valid catalog meets the resolved
statement's schema link. Proof sketch: errors are trivial; a found view is a
non-table position for {name}`Catalog.DropClosed.single`, and IF EXISTS can drop nothing. -/
theorem resolveDropView_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropView catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropView_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

end Belay.Sqlite.Model
