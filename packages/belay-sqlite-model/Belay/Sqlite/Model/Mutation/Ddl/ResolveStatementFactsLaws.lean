module

import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import all Belay.Sqlite.Model.Catalog.DatabaseData
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Resolution.Exec
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Resolution.Ddl.CreateIndexLaws
import Belay.Sqlite.Model.Resolution.Ddl.CreateTableLaws
import Belay.Sqlite.Model.Resolution.Ddl.DdlOutcomeLaws
import Belay.Sqlite.Model.Resolution.Ddl.DefinitionStatementLaws
import Belay.Sqlite.Model.Resolution.Ddl.DropLaws
import Belay.Sqlite.Model.Resolution.Ddl.PragmaLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaObjectLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Resolution.Ddl.MaterializedResolutionLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import Belay.Sqlite.Model.Resolution.Select.SelectStatementLaws
import Belay.Sqlite.Model.Resolution.StatementAttr
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Ddl.RenameLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Every successful {name}`resolveStatementRun` gives a {name}`ResolverCertificate` for the chosen
local catalog, for any read environment. Its state
equation needs no validity or mode premise; its schema link accepts any valid
current-catalog limits; its next-state validity requires execution mode and
valid current and saved input catalogs at the context profile limits.
For example, the state equation also applies in resolution-only mode. Use the
certificate fields separately when only one guarantee is needed. Proof sketch:
transaction cases copy the appropriate catalogs; ordinary and wrapped writes
use their leaf resolver facts through the two certificate transport laws. -/
theorem resolveStatementRun_certificate (context : ResolveContext) (state next : ResolveState)
    (statement : Syntax.Statement) (resolved : Resolved.Statement)
    (env : ReadEnvironment)
    (ok : (resolveStatementRun context state statement env).drop = .ok (resolved, next)) :
    ResolverCertificate context state resolved next := by
  cases statement
  all_goals simp only [statement_arms] at ok
  case begin => cases ok; exact ResolverCertificate.begin context state
  case commit => cases ok; exact ResolverCertificate.commit context state
  case rollback => cases ok; exact ResolverCertificate.rollback context state
  case createTableAs =>
    apply certificate_withCatalog ok
    intro statement after found
    rcases resolveCreateTableAs_cases found with ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨table, _, _, _, rfl, rfl, fresh, ordinary, supported, plain⟩
    · exact ⟨by rw [Resolved.Statement.applyCatalog_eq], by rw [Resolved.Statement.isControl_eq],
        fun _ _ => trivial, fun _ valid => valid⟩
    · exact ⟨by rw [Resolved.Statement.applyCatalog_eq], by rw [Resolved.Statement.isControl_eq],
        fun _ _ => Catalog.DropClosed.nil _, fun _ valid => valid.drop (Catalog.DropClosed.nil _)⟩
    · exact ⟨by rw [Resolved.Statement.applyCatalog_eq], by rw [Resolved.Statement.isControl_eq],
        fun _ _ => rfl, fun _ valid => valid.appendTableWithSequence fresh ordinary supported
          (by simp [CatalogTable.autoKeySupported, plain]) (by simp [plain])⟩
  case createTable name columns constraints options ifNotExists =>
    apply certificate_withCatalog ok
    intro statement after found
    rcases resolveCreateTableIf_cases found with ⟨rfl, rfl⟩ | found
    · exact ⟨by rw [Resolved.Statement.applyCatalog_eq], by rw [Resolved.Statement.isControl_eq],
        fun _ _ => Catalog.DropClosed.nil _, fun _ valid => valid.drop (Catalog.DropClosed.nil _)⟩
    obtain ⟨equal, control⟩ := resolveCreateTable_applyCatalog _ _ _ _ _ _ _ _ found
    exact ⟨equal, control, fun _ _ => resolveCreateTable_schemaLink _ _ _ _ _ _ _ _ found,
      fun execution valid => resolveCreateTable_valid _ _ _ _ _ _ _ _ valid execution found⟩
  case createView name ifNotExists columns query subqueries =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveCreateView_applyCatalog _ _ _ _ _ _ found
    exact ⟨equal, control, fun _ _ => resolveCreateView_schemaLink _ _ _ _ _ _ found,
      fun _ valid => resolveCreateView_valid _ _ _ _ _ _ _ valid found⟩
  case createIndex name unique table terms filter ifNotExists =>
    apply certificate_withCatalog ok
    intro statement after found
    rcases resolveCreateIndexIf_cases found with ⟨rfl, rfl⟩ | found
    · exact ⟨by rw [Resolved.Statement.applyCatalog_eq], by rw [Resolved.Statement.isControl_eq],
        fun _ _ => Catalog.DropClosed.nil _, fun _ valid => valid.drop (Catalog.DropClosed.nil _)⟩
    obtain ⟨equal, control⟩ := resolveCreateIndex_applyCatalog _ _ _ _ _ _ _ _ _ found
    exact ⟨equal, control, fun _ _ => resolveCreateIndex_schemaLink _ _ _ _ _ _ _ _ _ found,
      fun _ valid => resolveCreateIndex_valid _ _ _ _ _ _ _ _ _ valid found⟩
  case addColumn table column =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveAddColumn_applyCatalog _ _ _ _ _ _ _ found
    exact ⟨equal, control, fun _ _ => resolveAddColumn_schemaLink _ _ _ _ _ _ _ found,
      fun _ valid => resolveAddColumn_valid _ _ _ _ _ _ _ valid found⟩
  case renameTable table newName =>
    apply certificate_withCatalog ok
    intro statement after found
    have outcome := resolveRenameTable_outcome _ _ _ _ _ _ found
    refine ⟨outcome.applyCatalog.1, outcome.applyCatalog.2, ?_, fun _ valid =>
      (Catalog.valid_iff_supported _ _).mpr (outcome.valid ((Catalog.valid_iff_supported _ _).mp valid))⟩
    intro limits valid
    rcases outcome with ⟨_, _, rfl⟩ | ⟨rfl, outline, _⟩
    · trivial
    · exact outline
  case renameColumn table column newName columnToken quoted =>
    apply certificate_withCatalog ok
    intro statement after found
    have outcome := resolveRenameColumn_outcome _ _ _ _ _ _ _ _ _ found
    refine ⟨outcome.applyCatalog.1, outcome.applyCatalog.2, ?_, fun _ valid =>
      (Catalog.valid_iff_supported _ _).mpr (outcome.valid ((Catalog.valid_iff_supported _ _).mp valid))⟩
    intro limits valid
    rcases outcome with ⟨_, _, rfl⟩ | ⟨rfl, outline, _⟩
    · trivial
    · exact outline
  case dropColumn table column columnToken =>
    apply certificate_withCatalog ok
    intro statement after found
    have outcome := resolveDropColumn_outcome _ _ _ _ _ _ _ found
    refine ⟨outcome.applyCatalog.1, outcome.applyCatalog.2, ?_, fun _ valid =>
      (Catalog.valid_iff_supported _ _).mpr (outcome.valid ((Catalog.valid_iff_supported _ _).mp valid))⟩
    intro limits valid
    rcases outcome.cases with ⟨_, rfl⟩ | ⟨_, _, rfl, stored, droppable⟩
    · trivial
    · exact ⟨droppable, stored⟩
  case dropTable name ifExists =>
    apply certificate_withWrite ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveDropTable_applyCatalog _ _ _ _ _ found
    exact ⟨equal, control, fun _ valid => resolveDropTable_schemaLink _ _ _ valid found,
      fun _ valid => resolveDropTable_valid _ _ _ _ _ _ valid found⟩
  case dropView name ifExists =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveDropView_applyCatalog _ _ _ _ _ found
    exact ⟨equal, control, fun _ valid => resolveDropView_schemaLink _ _ _ valid found,
      fun _ valid => resolveDropView_valid _ _ _ _ _ _ valid found⟩
  case dropIndex name ifExists =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveDropIndex_applyCatalog _ _ _ _ _ found
    exact ⟨equal, control, fun _ valid => resolveDropIndex_schemaLink _ _ _ valid found,
      fun _ valid => resolveDropIndex_valid _ _ _ _ _ _ valid found⟩
  case createTrigger name ifNotExists time event table condition body =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveCreateTrigger_applyCatalog _ _ _ _ _ _ found
    exact ⟨equal, control, fun _ _ => resolveCreateTrigger_schemaLink _ _ _ _ _ _ found,
      fun _ valid => resolveCreateTrigger_valid _ _ _ _ _ _ _ valid found⟩
  case dropTrigger name ifExists =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨equal, control⟩ := resolveDropTrigger_applyCatalog _ _ _ _ _ found
    exact ⟨equal, control, fun _ valid => resolveDropTrigger_schemaLink _ _ _ valid found,
      fun _ valid => resolveDropTrigger_valid _ _ _ _ _ _ valid found⟩
  case insert table columns rows conflicts algorithm returning subqueries =>
    apply certificate_withWrite ok
    intro statement after found
    obtain ⟨same, unchanged, control⟩ := resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveInsert_same _ _ _ _ _ _ _ _ _ _ _ _ h) found
    refine ⟨same.trans unchanged.symm, control, ?_, fun _ valid => same ▸ valid⟩
    intro limits valid
    exact resolveCommonTableWrite_schemaLink _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveInsert_schemaLink _ _ _ _ _ _ _ _ _ _ _ _ h) found
  case insertSelect table columns body conflicts algorithm returning =>
    apply certificate_withWrite ok
    intro statement after found
    obtain ⟨same, unchanged, control⟩ := resolveInsertQuery_same _ _ _ _ _ _ _ _ _ _ found
    refine ⟨same.trans unchanged.symm, control, ?_, fun _ valid => same ▸ valid⟩
    intro limits valid
    obtain ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩ := resolveInsertQuery_form _ _ _ _ _ _ _ _ _ _ found <;>
      trivial
  case update table assignments filter returning subqueries alias =>
    apply certificate_withWrite ok
    intro statement after found
    obtain ⟨same, unchanged, control⟩ := resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveUpdate_same _ _ _ _ _ _ _ _ _ _ _ h) found
    refine ⟨same.trans unchanged.symm, control, ?_, fun _ valid => same ▸ valid⟩
    intro limits valid
    exact resolveCommonTableWrite_schemaLink _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveUpdate_schemaLink _ _ _ _ _ _ _ _ _ _ _ h) found
  case delete table filter returning subqueries alias =>
    apply certificate_withWrite ok
    intro statement after found
    obtain ⟨same, unchanged, control⟩ := resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveDelete_same _ _ _ _ _ _ _ _ _ _ h) found
    refine ⟨same.trans unchanged.symm, control, ?_, fun _ valid => same ▸ valid⟩
    intro limits valid
    exact resolveCommonTableWrite_schemaLink _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveDelete_schemaLink _ _ _ _ _ _ _ _ _ _ h) found
  case pragma pragma =>
    have link := resolveStatementPragma_schemaLink ok
    rcases resolveStatementPragma_cases ok with ⟨setting, on, rfl, rfl⟩ | ⟨rfl, unchanged, control⟩
    · exact ⟨(state.after_setting setting on).symm, fun _ _ => link, fun _ valid => valid.set setting on⟩
    · refine ⟨?_, fun _ _ => link, fun _ valid => valid⟩
      rw [ResolveState.after_of_isControl _ control, unchanged]
  case select results source joins filter groupBy orderBy limit offset subqueries having distinct =>
    apply certificate_withCatalog ok
    intro statement after found
    obtain ⟨same, unchanged, control⟩ := resolveSelect_same _ _ _ _ _ _ found
    exact ⟨same.trans unchanged.symm, control, fun _ _ => resolveSelect_schemaLink _ _ _ _ _ _ found,
      fun _ valid => same ▸ valid⟩

/-- Single-image resolution inherits the local catalog guarantees.
Proof sketch: {name}`resolveStatement_local` supplies the successful run
in the default read environment. -/
theorem resolveStatement_certificate (context : ResolveContext) (state next : ResolveState)
    (statement : Syntax.Statement) (resolved : Resolved.Statement)
    (ok : resolveStatement context state statement = .ok (resolved, next)) :
    ResolverCertificate context state resolved next :=
  resolveStatementRun_certificate context state next statement resolved {} (resolveStatement_local ok)

/-! {name}`resolveStatement_certificate` proves state equality, schema linkage and
execution-mode validity in one syntax dispatch. Script, frame and admission
proofs use its fields with their separate premises; catalog and write attachments
share the transports of {name}`ResolverCertificate`. -/

/-! The catalog that a resolved statement leaves (ADR 0022, D3, slice 4): for a valid resolution state in
execution mode, the catalog that {lit}`Resolved.Statement.applyCatalog` gives for a resolved statement is
valid, and the index of a resolved CREATE INDEX is supported for the width of its table. These are the
facts that the statement theorems of "catalog supported" and of "keys unique" ask for CREATE INDEX. -/

/-- The catalog effect of a certified statement preserves validity in execution mode.
Proof sketch: control statements leave the catalog intact. For every other
statement, the certificate identifies the result with the next valid catalog. -/
theorem ResolverCertificate.applyCatalog_valid {context : ResolveContext}
    {state next : ResolveState} {resolved : Resolved.Statement}
    (certificate : ResolverCertificate context state resolved next) (execution : context.mode = .execution)
    (valid : state.Valid context.profile.limits) :
    (resolved.applyCatalog state.catalog).Valid context.profile.limits := by
  cases control : resolved.isControl
  · have after := certificate.after
    rw [state.after_of_isControl control] at after
    have valid' := certificate.valid execution valid
    rw [after] at valid'
    exact ((ResolveState.valid_iff _ _).mp valid').1
  · rw [Resolved.Statement.applyCatalog_of_control control]
    exact ((ResolveState.valid_iff _ _).mp valid).1

/-- Single-image resolution preserves catalog validity in execution mode.
Proof sketch: apply {name}`ResolverCertificate.applyCatalog_valid` to the certificate
of the resolved statement. -/
theorem resolveStatement_applyCatalog_valid (context : ResolveContext) (state next : ResolveState)
    (statement : Syntax.Statement) (resolved : Resolved.Statement) (execution : context.mode = .execution)
    (valid : state.Valid context.profile.limits)
    (ok : resolveStatement context state statement = .ok (resolved, next)) :
    (resolved.applyCatalog state.catalog).Valid context.profile.limits :=
  (resolveStatement_certificate context state next statement resolved ok).applyCatalog_valid execution valid

/-- The catalog and row-store guards used by execution for a resolved statement.
* CREATE TABLE (with or without a query), VIEW and TRIGGER append at the end of aligned catalog and row lists.
* CREATE INDEX also reads an existing table. ADD COLUMN reads an existing table.
* A rewrite keeps the outline. DROP COLUMN passes {name}`Database.runsDropColumn`.
* Other statement kinds impose no guard here.

A separate data constraint can still fail, for example on duplicate keys of a UNIQUE index. -/
def Resolved.Statement.StepGuards (db : Database) : Resolved.Statement → Prop
  | .createTableAs pos .. | .createTable pos .. | .createView pos .. | .createTrigger pos .. =>
    pos = db.catalog.length ∧ db.rows.length = db.catalog.length
  | .createIndex pos _ index =>
    pos = db.catalog.length ∧ db.rows.length = db.catalog.length ∧ (db.table index.table).isSome = true
  | .addColumn pos .. => (db.table pos).isSome = true
  | .rewrite renamed => db.catalog.sameOutline renamed = true
  | .dropColumn pos index stored => db.runsDropColumn pos index stored = true
  | .drop .. | .begin | .commit | .rollback | .insert .. | .update .. | .upsert ..
  | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- For each statement resolved on the catalog of a valid database, its {name}`Resolved.Statement.StepGuards`
hold. Proof sketch: {name}`ResolverCertificate.link` supplies the catalog facts. Validity aligns the row
stores. A table lookup maps the catalog table to its stored rows. DROP COLUMN stores exactly the catalog
after dropping the column, so both outline checks compare it to itself. -/
theorem step_guards_hold {context : ResolveContext} {state after : ResolveState} {statement : Syntax.Statement}
    {resolved : Resolved.Statement} {database : Database} {profile : Profile}
    (found : resolveStatement context state statement = .ok (resolved, after))
    (same : state.catalog = database.catalog) (valid : database.Valid profile) :
    resolved.StepGuards database := by
  have link := (resolveStatement_certificate _ _ _ _ _ found).link _ (same ▸ valid.admitted.catalogSupported)
  rw [same] at link
  have aligned := ((Database.RowsShaped_iff _).mp valid.admitted.rowsShaped).1
  cases resolved <;> try trivial
  all_goals try exact ⟨link, aligned⟩
  case createIndex => exact ⟨link.1, aligned, by simpa [Database.table_eq] using link.2⟩
  case addColumn => simpa [Resolved.Statement.StepGuards, Database.table_eq] using link.1
  case dropColumn =>
    obtain ⟨droppable, rfl⟩ := link
    simp [Resolved.Statement.StepGuards, Database.runsDropColumn, droppable, Catalog.keepsOutline]

/-- The execution guards check table presence, catalog shape and row alignment by statement.
Proof sketch: inspect each statement constructor. -/
theorem Resolved.Statement.stepGuards_iff (statement : Resolved.Statement) (db : Database) :
    statement.StepGuards db ↔ match statement with
  | .createTableAs pos .. | .createTable pos .. | .createView pos .. | .createTrigger pos .. =>
    pos = db.catalog.length ∧ db.rows.length = db.catalog.length
  | .createIndex pos _ index =>
    pos = db.catalog.length ∧ db.rows.length = db.catalog.length ∧ (db.table index.table).isSome = true
  | .addColumn pos .. => (db.table pos).isSome = true
  | .rewrite renamed => db.catalog.sameOutline renamed = true
  | .dropColumn pos index stored => db.runsDropColumn pos index stored = true
  | .drop .. | .begin | .commit | .rollback | .insert .. | .update .. | .upsert ..
  | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True := by
  cases statement <;> rfl

end Belay.Sqlite.Model
