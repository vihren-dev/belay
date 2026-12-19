import Belay.Sqlite.Claims.DerivedColumnMigration

set_option doc.verso true

namespace Belay.Sqlite.DerivedColumnMigration
open Belay.Sqlite.Model

/-- The facts that move a read across the migration at a site, from the expression to the stored column. In
plain words, the read gives the output of a simple scan that returns old columns. Before the migration the scan has
one filter, and after it has another, which may read the new column. On the rows of the table the two
filters must keep the same rows, where a row after the migration is the old row with the stored value of
the expression appended. The fields are:

* On connections with the original and migrated catalogs, the two actual outputs match a simple scan of the table at its position with these filters and the same result columns.
  The result names are arbitrary.
* Both queries are calm, and the result columns read only old columns.
* {lit}`agree`: when the rows of the table are wide, on every original row, in the context of the bound
  parameters, the second filter on the row with the stored value appended keeps the row exactly when the
  first filter keeps the original row.

The stored value is the value of {name}`Site.assigned` after the affinity of the new column. The
agreement does not require the two filters to be comparisons, and it does not mention {lit}`lower`. -/
structure Site.LookupMove {database : Database.Raw} {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {value : Syntax.Expr} (site : Site database tableName definition value)
    (triggers : List (Identifier × CatalogTrigger)) (original replacement : Syntax.Statement)
    (parameters : List Value) where
  /-- The filter of the original query. -/
  beforeFilter : Option Resolved.Expr
  /-- The filter of the replacement query. -/
  afterFilter : Option Resolved.Expr
  /-- The result columns of both queries. -/
  columns : List Resolved.Output
  /-- The result columns read only old columns. -/
  columnsBelow : ∀ output ∈ columns, output.readsBelow site.table.shape.columns.length = true
  /-- For every connection with the original catalog, there are result names such that
  at every clock and index, the original statement with the fixed parameters gives the output of the scan with the before filter. -/
  outputBefore : ∀ connection : Connection, connection.resolveState.catalog = database.catalog →
    ∃ names, ∀ clock index, (runScriptStep runContext clock index connection original parameters).output =
      resolvedStepOutput clock index connection parameters (.query
        (Resolved.Query.simple [Resolved.QuerySource.first site.position] beforeFilter columns names) [])
  /-- For every connection with the migrated catalog, there are result names such that
  at every clock and index, the replacement statement with the fixed parameters gives the output of the scan with the after filter. -/
  outputAfter : ∀ connection : Connection, connection.resolveState.catalog = (site.reached triggers).catalog →
    ∃ names, ∀ clock index, (runScriptStep runContext clock index connection replacement parameters).output =
      resolvedStepOutput clock index connection parameters (.query
        (Resolved.Query.simple [Resolved.QuerySource.first site.position] afterFilter columns names) [])
  /-- The original query is calm. -/
  calmBefore : ∀ names, (Resolved.Statement.query
    (Resolved.Query.simple [Resolved.QuerySource.first site.position] beforeFilter columns names) []).Calm
  /-- The replacement query is calm. -/
  calmAfter : ∀ names, (Resolved.Statement.query
    (Resolved.Query.simple [Resolved.QuerySource.first site.position] afterFilter columns names) []).Calm
  /-- When the rows of the table are wide, the filters keep the same rows of the migrated table. -/
  agree : site.table.RowsWide → ∀ cells ∈ Resolved.sourceRows site.table,
    (afterFilter.all fun condition => Resolved.truthy (condition.eval (Resolved.EvalContext.bound parameters)
      (cells ++ [Value.store site.column.affinity (site.assigned.eval (Resolved.EvalContext.plain 0) cells)]))) =
      (beforeFilter.all fun condition => Resolved.truthy (condition.eval (Resolved.EvalContext.bound parameters) cells))

/-- The facts that keep a read as it is across the migration at a site. The actual statement matches a calm
simple scan that returns and filters only old columns. This holds at every clock, index and list of bound
values, before and after the migration. The result names can differ. For example, a lookup
that does not mention the new column resolves the same way, and a {lit}`SELECT *` does not. -/
structure Site.ReadPreserved {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr}
    (site : Site database tableName definition value) (triggers : List (Identifier × CatalogTrigger))
    (statement : Syntax.Statement) where
  /-- The filter of the query. -/
  filter : Option Resolved.Expr
  /-- The result columns of the query. -/
  columns : List Resolved.Output
  /-- The filter reads only old columns. -/
  filterBelow : ∀ condition ∈ filter, condition.readsBelow site.table.shape.columns.length = true
  /-- The result columns read only old columns. -/
  columnsBelow : ∀ output ∈ columns, output.readsBelow site.table.shape.columns.length = true
  /-- For every connection with the original catalog, there are result names such that
  at every clock and index, the actual statement for every parameter list gives the output of the scan with the specified filter. -/
  outputBefore : ∀ connection : Connection, connection.resolveState.catalog = database.catalog →
    ∃ names, ∀ clock index parameters, (runScriptStep runContext clock index connection statement parameters).output =
      resolvedStepOutput clock index connection parameters (.query
        (Resolved.Query.simple [Resolved.QuerySource.first site.position] filter columns names) [])
  /-- For every connection with the migrated catalog, there are result names such that
  at every clock and index, the actual statement for every parameter list gives the output of the scan with the specified filter. -/
  outputAfter : ∀ connection : Connection, connection.resolveState.catalog = (site.reached triggers).catalog →
    ∃ names, ∀ clock index parameters, (runScriptStep runContext clock index connection statement parameters).output =
      resolvedStepOutput clock index connection parameters (.query
        (Resolved.Query.simple [Resolved.QuerySource.first site.position] filter columns names) [])
  /-- The query is calm. -/
  calm : ∀ names, (Resolved.Statement.query
    (Resolved.Query.simple [Resolved.QuerySource.first site.position] filter columns names) []).Calm

/-! The reads that a migration which adds a column, backfills it from an expression and registers triggers
moves or keeps (ADR 0017, S6). {lit}`Site.LookupMove` states what moves a read from the expression to the
stored column, and {lit}`Site.ReadPreserved` states what keeps a read as it is. For each, a theorem gives the
equal outputs of the steps before and after the migration. -/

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

/-! Reads across a migration that adds a column, backfills it from an expression and registers triggers
(ADR 0017, S6), as migration-pattern claims. The theorems give the claims for every valid database that has
a site: a read that {lit}`Site.LookupMove` moves keeps its result, and a read that {lit}`Site.ReadPreserved` keeps
is preserved. -/

/-- For a database with a {name}`Site`, a migration that succeeds, and two statements whose steps
have equal outputs on the original connection and on any connection with the migrated database, the
first statement translates into the second after the migration, when neither statement is written as
INSERT from a query (such a statement has one execution, and so has each statement of the
migration). The equal-outputs premise must hold for every clock index after the migration and gets
the table's row facts; so must the premise of equal predicates of permitted results
({name}`runScriptPermits`, ADR 0035 D9). The result covers the actual run and every raw or concrete
branch. Proof sketch: success of the sent script gives the model run; {name}`derivedColumn_state`
gives its reached connection; every branch reaches the same connection
({name}`sendStatements_branch_shape`); and equal step outputs give equal observations
({name}`sendStatements_single_observations`, {name}`Migration.translatesAt_of_observations`). -/
theorem translatesAt_of_outputs (tableName : Identifier) (definition : Syntax.ColumnDefinition)
    (value : Syntax.Expr) (addValues updateValues : List Value)
    (triggers : List ((Identifier × CatalogTrigger) × List Value))
    (db : Database) (env : Env) (site : Site db.raw tableName definition value)
    (original replacement : Syntax.Statement) (originalParameters replacementParameters : List Value)
    (originalSingle : original.isInsertSelect = false) (replacementSingle : replacement.isInsertSelect = false)
    (outputs : site.table.RowsWide → site.table.RowsAliased → site.position < db.raw.rows.length →
      ∀ (migrated : Connection) (after : Nat),
        migrated.state.database = site.reached (triggers.map (·.1)) →
        (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) original originalParameters).output =
          (runScriptStep runContext env.clock after migrated replacement
              replacementParameters).output)
    (permits : site.table.RowsWide → site.table.RowsAliased → site.position < db.raw.rows.length →
      ∀ (migrated : Connection) (after : Nat),
        migrated.state.database = site.reached (triggers.map (·.1)) → ∀ result,
        runScriptPermits runContext env.clock 0 (db.raw.connection env.counters) original
            originalParameters result ↔
          runScriptPermits runContext env.clock after migrated replacement replacementParameters
              result) :
    Migration.TranslatesAt
      (send (migration tableName definition value addValues updateValues triggers))
      (fun _ => True) (send ⟨[(original, originalParameters)]⟩) (send ⟨[(replacement, replacementParameters)]⟩)
      (ExecutionContext.initial db env) := by
  rintro ⟨_, success⟩
  have wide : site.table.RowsWide := db.valid.admitted.rowsWide site.position site.table site.present
  have aliased : site.table.RowsAliased := db.valid.admitted.rowsAliased site.position site.table site.present
  have aligned : site.position < db.raw.rows.length := by
    rw [db.valid.admitted.rowsShaped.1]; exact Database.table_lt site.present
  have reachedSuccess : (sendStatements (migration tableName definition value addValues updateValues triggers).statements).SucceedsFrom
      env.clock 0 (db.raw.connection env.counters) := success
  have ok : List.allOk (runScriptFrom runContext env.clock 0 (db.raw.connection env.counters)
      (derivedColumnScript tableName definition value addValues updateValues triggers)).outputs = true :=
    Sql.allOk_of_succeedsFrom_send _ _ _ _ reachedSuccess
  obtain ⟨run, hrun⟩ : ∃ run, run = runScriptFrom runContext env.clock 0 (db.raw.connection env.counters)
      (derivedColumnScript tableName definition value addValues updateValues triggers) := ⟨_, rfl⟩
  obtain ⟨counters, hconn, hlength⟩ := site.run_state addValues updateValues triggers
    (connection := db.raw.connection env.counters) (clock := env.clock) (index := 0) rfl wide aliased rfl rfl ok
  rw [← hrun] at hconn
  have uniform : ∀ branch, (send (migration tableName definition value addValues updateValues triggers)).Branch
      env.clock 0 (db.raw.connection env.counters) branch →
      branch.connection = run.connection ∧ branch.outputs.length = run.outputs.length := by
    intro branch reached
    rw [hrun]
    exact sendStatements_branch_shape _ _ _ _ branch
      (ScriptConditionsWith.of_not_insertSelect runContext _ _ _ _
        (migration_noInsertSelect _ _ _ _ _ _)) reached
  have database : run.connection.state.database = site.reached (triggers.map (·.1)) := by
    rw [hconn]
  obtain ⟨actual, branches⟩ := sendStatements_single_observations original replacement originalParameters
    replacementParameters env.clock env.clock 0 (0 + run.outputs.length) (db.raw.connection env.counters)
    run.connection
    (fun _ _ _ step => by
      obtain ⟨resolved, after, _, found, _⟩ := runScriptStep_execution_runs step
      exact runScriptStep_others step found (resolveStatement_single _ _ after original resolved originalSingle found))
    (fun _ _ _ step => by
      obtain ⟨resolved, after, _, found, _⟩ := runScriptStep_execution_runs step
      exact runScriptStep_others step found (resolveStatement_single _ _ after replacement resolved replacementSingle found))
    (outputs wide aliased aligned run.connection (0 + run.outputs.length) database)
    (permits wide aliased aligned run.connection (0 + run.outputs.length) database)
  have actualBranch := Sql.Branch.actual (send (migration tableName definition value addValues updateValues triggers))
    env.clock 0 (db.raw.connection env.counters)
  obtain ⟨sameConnection, sameCount⟩ := uniform _ actualBranch
  refine Migration.translatesAt_of_observations _ _ _ (ExecutionContext.initial db env) success
    (by dsimp only [ExecutionContext.initial]; rw [sameConnection, sameCount]; exact actual)
    fun observation => (branches observation).trans ⟨?_, ?_⟩
  · intro ⟨result, branch, seen⟩
    exact ⟨_, actualBranch, result, by dsimp only [ExecutionContext.initial]; rw [sameConnection, sameCount]; exact branch, seen⟩
  · rintro ⟨first, ran, result, branch, seen⟩
    obtain ⟨oneConnection, oneCount⟩ := uniform _ ran
    exact ⟨result, by dsimp only [ExecutionContext.initial] at branch; rw [oneConnection, oneCount] at branch; exact branch, seen⟩

/-- For every class of valid databases that each give a {name}`Site`, complete environment and read
that is moved by {name}`Site.LookupMove` for the site of the database, if the migration succeeds,
then the original statement and the replacement statement have equal actual values and traces and
the same set of branch observations. The statements are read-only. The class of databases and its
site for each database are arguments, so a caller can use a narrower description of a site than the
general one, such as one that names the id and the source column. Plain words: for every such
database and environment, if the migration succeeds, the read before it gives the same result as the
moved read after it. The table, the column definition, the written expression, the triggers and the
values bound to the statements are arbitrary within the premises of the site. Proof sketch:
{name}`translatesAt_of_outputs` with {name}`Model.derivedColumn_lookup_outputs` for the supplied
queries; equal outputs give equal predicates of permitted results
({name}`runScriptPermits_iff_of_output_eq`). -/
theorem queryTranslates (tableName : Identifier) (definition : Syntax.ColumnDefinition) (value : Syntax.Expr)
    (addValues updateValues : List Value) (triggers : List ((Identifier × CatalogTrigger) × List Value))
    (original replacement : Syntax.Statement) (parameters : List Value)
    (originalReads : original.readsOnly = true) (replacementReads : replacement.readsOnly = true)
    (originalSingle : original.isInsertSelect = false) (replacementSingle : replacement.isInsertSelect = false)
    (domain : Database → Prop) (siteOf : ∀ db, domain db → Site db.raw tableName definition value)
    (move : ∀ (db : Database) (inside : domain db),
      (siteOf db inside).LookupMove (triggers.map (·.1)) original replacement parameters) :
    Migration.QueryTranslates
      (send (migration tableName definition value addValues updateValues triggers))
      ⟨[(original, parameters)]⟩ ⟨[(replacement, parameters)]⟩ domain
      (by simp [Script.isQuery, originalReads]) (by simp [Script.isQuery, replacementReads]) := by
  intro db inside env _
  have lookup := move db inside
  generalize siteOf db inside = site at lookup
  refine translatesAt_of_outputs tableName definition value addValues updateValues triggers db env site original
    replacement parameters parameters originalSingle replacementSingle
    (fun wide aliased aligned migrated after reached =>
      lookup.outputs env.clock 0 after rfl aligned reached wide aliased)
    fun wide aliased aligned migrated after reached =>
      runScriptPermits_iff_of_output_eq
          (lookup.outputs env.clock 0 after rfl aligned reached wide aliased)
          (lookup.listed env.clock 0 rfl)

/-- For every class of valid databases that each give a {name}`Site`, complete environment and read that
{name}`Site.ReadPreserved` keeps for the site of the database, if the migration succeeds, then the read gives the same actual
value and trace and the same set of branch observations after the migration as before it. Proof sketch:
{name}`translatesAt_of_outputs` with {name}`Model.derivedColumn_preserved_outputs` and
{name}`runScriptPermits_iff_of_output_eq`. -/
theorem queryPreserves (tableName : Identifier) (definition : Syntax.ColumnDefinition) (value : Syntax.Expr)
    (addValues updateValues : List Value) (triggers : List ((Identifier × CatalogTrigger) × List Value))
    (statement : Syntax.Statement) (parameters : List Value) (reads : statement.readsOnly = true)
    (single : statement.isInsertSelect = false)
    (domain : Database → Prop) (siteOf : ∀ db, domain db → Site db.raw tableName definition value)
    (kept : ∀ (db : Database) (inside : domain db), (siteOf db inside).ReadPreserved (triggers.map (·.1)) statement) :
    Migration.QueryPreserves
      (send (migration tableName definition value addValues updateValues triggers))
      ⟨[(statement, parameters)]⟩ domain (by simp [Script.isQuery, reads]) := by
  intro db inside env _
  have read := kept db inside
  generalize siteOf db inside = site at read
  refine translatesAt_of_outputs tableName definition value addValues updateValues triggers db env site statement
    statement parameters parameters single single
    (fun wide aliased aligned migrated after reached =>
      read.outputs parameters env.clock 0 after rfl aligned reached wide aliased)
    fun wide aliased aligned migrated after reached =>
      runScriptPermits_iff_of_output_eq
          (read.outputs parameters env.clock 0 after rfl aligned reached wide aliased)
          (read.listed parameters env.clock 0 rfl)

end Belay.Sqlite.DerivedColumnMigration
