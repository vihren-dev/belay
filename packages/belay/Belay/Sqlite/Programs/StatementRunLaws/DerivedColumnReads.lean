import Belay.Sqlite.Programs.StatementRunLaws.DerivedColumnMigration
import Belay.Sqlite.Schema.Columns.DerivedColumnReads
import Belay.Sqlite.Model.Programs.Scripts.PermittedSample

set_option doc.verso true

/-! The reads that a migration which adds a column, backfills it from an expression and registers triggers
moves or keeps (ADR 0017, S6). {lit}`Site.LookupMove` states what moves a read from the expression to the
stored column, and {lit}`Site.ReadPreserved` states what keeps a read as it is. For each, a theorem gives the
equal outputs of the steps before and after the migration. -/

namespace Belay.Sqlite.DerivedColumnMigration
open Belay.Sqlite.Model

/-- For every site, move of a read, connection on the site's database and connection on the migrated
database, with an aligned table of wide aliased rows, the steps of the original and replacement statements
have equal outputs, at any clocks and statement indexes. Proof sketch:
{name}`Model.derivedColumn_lookup_outputs` with the scan output witnesses, calm facts and agreement of the move. -/
theorem Site.LookupMove.outputs {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} {site : Site database tableName definition value}
    {triggers : List (Identifier × CatalogTrigger)} {original replacement : Syntax.Statement}
    {parameters : List Value} (lookup : site.LookupMove triggers original replacement parameters)
    (clock : Option Clock) (before after : Nat) {connection migrated : Connection}
    (same : connection.state.database = database) (aligned : site.position < database.rows.length)
    (reached : migrated.state.database = site.reached triggers)
    (wide : site.table.RowsWide) (aliased : site.table.RowsAliased) :
    (runScriptStep runContext clock before connection original parameters).output =
      (runScriptStep runContext clock after migrated replacement parameters).output := by
  obtain ⟨names, outputBefore⟩ := lookup.outputBefore connection
    (by simp [Connection.resolveState, same])
  obtain ⟨afterNames, outputAfter⟩ := lookup.outputAfter migrated
    (by simp [Connection.resolveState, reached])
  rw [outputBefore clock before, outputAfter clock after]
  refine derivedColumn_lookup_outputs clock before after connection migrated
    parameters site.position site.table site.column site.assigned triggers lookup.beforeFilter lookup.afterFilter
    lookup.columns names afterNames (by rw [same]; exact site.present) (by rw [same]; exact aligned)
    (by rw [reached, same]; rfl) wide aliased (assignedExpression_readsBelow site.below) site.keysInside site.plain
    (by simp [Site.column, definedColumn]) (lookup.calmBefore names)
    (lookup.calmAfter afterNames) lookup.columnsBelow (lookup.agree wide)

/-- For the premises of {name}`Site.LookupMove.outputs`, the original statement's step on the first
connection has the rows of some result as its output, and the replacement statement's step on the migrated
connection has the same rows. Plain words: a moved read returns rows, and the same rows before and after.
Proof sketch: the output of a calm read of one table is the bag of the query result ({name}`Output.bag`,
{name}`Model.Resolved.Query.simpleTable_checks`), and {name}`Site.LookupMove.outputs` equates the two. -/
theorem Site.LookupMove.rows {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} {site : Site database tableName definition value}
    {triggers : List (Identifier × CatalogTrigger)} {original replacement : Syntax.Statement}
    {parameters : List Value} (lookup : site.LookupMove triggers original replacement parameters)
    (clock : Option Clock) (before after : Nat) {connection migrated : Connection}
    (same : connection.state.database = database) (aligned : site.position < database.rows.length)
    (reached : migrated.state.database = site.reached triggers)
    (wide : site.table.RowsWide) (aliased : site.table.RowsAliased) :
    ∃ rows, (runScriptStep runContext clock before connection original parameters).output = .rows rows ∧
      (runScriptStep runContext clock after migrated replacement parameters).output = .rows rows := by
  obtain ⟨names, outputBefore⟩ := lookup.outputBefore connection
    (by simp [Connection.resolveState, same])
  have calm := lookup.calmBefore names
  have present : connection.state.database.table site.position = some site.table := by rw [same]; exact site.present
  have rows : (runScriptStep runContext clock before connection original parameters).output =
      Output.bag ((Resolved.Query.simple [Resolved.QuerySource.first site.position] lookup.beforeFilter
        lookup.columns names).results (Resolved.EvalContext.bound parameters) (Resolved.sourceRows site.table)) := by
    rw [outputBefore clock before]
    exact resolvedStepOutput_simpleTable clock before connection parameters present calm
  exact ⟨_, rows, (lookup.outputs clock before after same aligned reached wide aliased).symm.trans rows⟩

/-- For every site, read kept by {name}`Site.ReadPreserved`, connection on the site's database and connection
on the migrated database, with an aligned table of wide aliased rows, the steps of the statement on the two
connections have equal outputs, at any clocks and statement indexes. Proof sketch:
{name}`Model.derivedColumn_preserved_outputs` with the witnessed scan outputs and calmness of the read. -/
theorem Site.ReadPreserved.outputs {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} {site : Site database tableName definition value}
    {triggers : List (Identifier × CatalogTrigger)} {statement : Syntax.Statement}
    (read : site.ReadPreserved triggers statement) (parameters : List Value)
    (clock : Option Clock) (before after : Nat) {connection migrated : Connection}
    (same : connection.state.database = database) (aligned : site.position < database.rows.length)
    (reached : migrated.state.database = site.reached triggers)
    (wide : site.table.RowsWide) (aliased : site.table.RowsAliased) :
    (runScriptStep runContext clock before connection statement parameters).output =
      (runScriptStep runContext clock after migrated statement parameters).output := by
  obtain ⟨names, outputBefore⟩ := read.outputBefore connection
    (by simp [Connection.resolveState, same])
  obtain ⟨afterNames, outputAfter⟩ := read.outputAfter migrated
    (by simp [Connection.resolveState, reached])
  rw [outputBefore clock before parameters, outputAfter clock after parameters]
  exact derivedColumn_preserved_outputs clock before after connection migrated parameters
    site.position site.table site.column site.assigned triggers read.filter read.columns names afterNames
    (by rw [same]; exact site.present) (by rw [same]; exact aligned) (by rw [reached, same]; rfl) wide aliased
    (assignedExpression_readsBelow site.below) site.keysInside site.plain (by simp [Site.column, definedColumn])
    (read.calm names) read.filterBelow read.columnsBelow

/-- For every lookup move of a site, clock, index and connection with the database of the site:
the step of the original statement is not a permitted result ({name}`Output.isPermitted` is
false), because it is a plain scan: no aggregate query and no DISTINCT. Proof sketch: the scan of
the lookup, {name}`resolvedStepOutput_query_isPermitted` and
{name}`Resolved.Query.permittedOn_of_plain`. -/
theorem Site.LookupMove.listed {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr}
    {site : Site database tableName definition value} {triggers : List (Identifier ×
      CatalogTrigger)}
    {original replacement : Syntax.Statement} {parameters : List Value}
    (lookup : site.LookupMove triggers original replacement parameters) (clock : Option Clock)
    (index : Nat) {connection : Connection} (same : connection.state.database = database) :
    (runScriptStep runContext clock index connection original parameters).output.isPermitted =
      false := by
  obtain ⟨names, outputBefore⟩ := lookup.outputBefore connection
    (by simp [Connection.resolveState, same])
  rw [outputBefore clock index]
  exact resolvedStepOutput_query_isPermitted fun _ => Resolved.Query.permittedOn_of_plain rfl rfl

/-- For every preserved read of a site, values, clock, index and connection with the database of
the site: the step of the statement is not a permitted result ({name}`Output.isPermitted` is
false), because it is a plain scan. Proof sketch: as {name}`Site.LookupMove.listed`. -/
theorem Site.ReadPreserved.listed {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr}
    {site : Site database tableName definition value} {triggers : List (Identifier ×
      CatalogTrigger)}
    {statement : Syntax.Statement} (read : site.ReadPreserved triggers statement)
    (parameters : List Value) (clock : Option Clock) (index : Nat) {connection : Connection}
    (same : connection.state.database = database) :
    (runScriptStep runContext clock index connection statement parameters).output.isPermitted =
      false := by
  obtain ⟨names, outputBefore⟩ := read.outputBefore connection
    (by simp [Connection.resolveState, same])
  rw [outputBefore clock index parameters]
  exact resolvedStepOutput_query_isPermitted fun _ => Resolved.Query.permittedOn_of_plain rfl rfl

end Belay.Sqlite.DerivedColumnMigration
