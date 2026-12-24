module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Common table expression errors retain the name that caused a WITH clause to fail. -/

namespace Belay.Sqlite.Model

/-- An invalid WITH definition, with the name as SQLite prints it. For example,
{lit}`WITH c AS (SELECT * FROM c) SELECT * FROM c` has a circular reference. -/
inductive CommonTableError where
  /-- Two definitions in one WITH clause have the same name. -/
  | duplicate (name : Identifier)
  /-- A definition reaches itself outside a permitted recursive term. -/
  | circular (name : Identifier)
  /-- The explicit column list has a different length from the result. -/
  | columns (name : Identifier) (values columns : Nat)
  /-- One recursive term has more than one direct reference to its CTE. -/
  | repeatedTable (name : Identifier)
  /-- A recursive term contains an additional, nested recursive reference. -/
  | repeatedReference (name : Identifier)
  /-- A recursive arm contains an aggregate query. -/
  | recursiveAggregate
  /-- A CTE is called with table-function arguments. -/
  | functionCall (name : Identifier)
  deriving Repr, DecidableEq

/-! View resolution reports a cycle or a shape mismatch against the view that caused it. -/

/-- A view-use error, with the declared view name for cycles and column counts,
and the written source name for a function call. These are SQLite errors. -/
inductive ViewError where
  /-- A used definition reaches the same view while it is being expanded. -/
  | circular (name : Identifier)
  /-- The explicit output list has a different length from the resolved body. -/
  | columns (name : Identifier) (expected actual : Nat)
  /-- A view is used with table-function arguments. -/
  | functionCall (name : Identifier)
  deriving Repr, DecidableEq

/-! The errors that {lit}`sqlite3_prepare_v2` reports for a statement (ADR 0013, D8) that
name no catalog object ({lit}`ExprError`), which the resolution of expressions and clauses
gives. {lit}`PrepareError` (in {lit}`StatementPrepareError`) carries them. -/

/-- An error that {lit}`sqlite3_prepare_v2` reports that names no catalog object: an error
of an expression, a clause or a definition, such as a name that is missing or ambiguous,
a misused function, a term out of range, a duplicate column, or a form that SQLite
refuses. {lit}`PrepareError.expression` carries them; resolution of expressions
({lit}`ValueIssue`) can give only these. -/
inductive ExprError where
  /-- An invalid WITH definition, as described by {name}`CommonTableError`. -/
  | commonTable (error : CommonTableError)
  /-- A failed use of a stored view, as described by {name}`ViewError`. -/
  | view (error : ViewError)
  /-- {lit}`object name reserved for internal use: %s` ({lit}`sqlite3CheckObjectName`). -/
  | reservedName (name : Identifier)
  /-- {lit}`too many columns on %s` ({lit}`sqlite3AddColumn`). -/
  | tooManyColumns (table : Identifier)
  /-- {lit}`duplicate column name: %s` ({lit}`sqlite3AddColumn`). -/
  | duplicateColumn (column : Identifier)
  /-- {lit}`table "%s" has more than one primary key` ({lit}`sqlite3AddPrimaryKey`). -/
  | multiplePrimaryKeys (table : Identifier)
  /-- {lit}`default value of column [%s] is not constant` ({lit}`sqlite3AddDefaultValue`). -/
  | defaultNotConstant (column : Identifier)
  /-- {lit}`table %S has no column named %s` (INSERT column list). -/
  | tableHasNoColumn (table column : Identifier)
  /-- {lit}`table %S has %d columns but %d values were supplied` (INSERT). -/
  | valueCount (table : Identifier) (columns values : Nat)
  /-- {lit}`%d values for %d columns` (INSERT with a column list). -/
  | valuesForColumns (values columns : Nat)
  /-- {lit}`all VALUES must have the same number of terms` ({lit}`sqlite3MultiValues`). -/
  | valuesDiffer
  /-- {lit}`table %s may not be altered` ({lit}`isAlterableTable`). -/
  | tableMayNotBeAltered (name : Identifier)
  /-- {lit}`table %s may not be indexed` ({lit}`sqlite3CreateIndex`). -/
  | tableMayNotBeIndexed (name : Identifier)
  /-- {lit}`Cannot add a PRIMARY KEY column` ({lit}`sqlite3AlterFinishAddColumn`). -/
  | cannotAddPrimaryKey
  /-- AUTOINCREMENT requires an INTEGER PRIMARY KEY that aliases the rowid. -/
  | autoIncrementKey
  /-- A WITHOUT ROWID table cannot allocate rowids. -/
  | autoIncrementWithoutRowid
  /-- {lit}`PRIMARY KEY missing on table %s`: a {lit}`WITHOUT ROWID` table without a primary
  key ({lit}`sqlite3EndTable`). -/
  | primaryKeyMissing (table : Identifier)
  /-- {lit}`Cannot add a UNIQUE column` ({lit}`sqlite3AlterFinishAddColumn`). -/
  | cannotAddUnique
  /-- {lit}`conflicting ON CONFLICT clauses specified`: two constraints of one index with
  different explicit {lit}`ON CONFLICT` algorithms. -/
  | conflictingAlgorithms
  /-- {lit}`no such column: %s` (name resolution of an expression or key). -/
  | noSuchColumn (name : Identifier)
  /-- {lit}`no such collation sequence: %s`: a {lit}`COLLATE` name other than {lit}`BINARY`,
  {lit}`NOCASE` and {lit}`RTRIM` (ADR 0014, D3). -/
  | noSuchCollation (name : Identifier)
  /-- {lit}`foreign key on %s should reference only one column of table %T`: a column's
  {lit}`REFERENCES` with more than one referenced column (ADR 0014, slice 4). -/
  | foreignKeyOneColumn (column table : Identifier)
  /-- {lit}`number of columns in foreign key does not match the number of columns in the
  referenced table`: a {lit}`FOREIGN KEY` with a column list of another length. -/
  | foreignKeyColumnCount
  /-- {lit}`unknown column "%s" in foreign key definition`: a {lit}`FOREIGN KEY` column that
  the table does not have. -/
  | unknownForeignKeyColumn (name : Identifier)
  /-- {lit}`cannot INSERT into generated column "%s"` (ADR 0014, slice 5). -/
  | insertGenerated (name : Identifier)
  /-- {lit}`cannot UPDATE generated column "%s"`. -/
  | updateGenerated (name : Identifier)
  /-- {lit}`generated columns cannot be part of the PRIMARY KEY`. -/
  | generatedInPrimaryKey
  /-- {lit}`cannot use DEFAULT on a generated column`: a DEFAULT after {lit}`AS`. -/
  | defaultOnGenerated
  /-- {lit}`error in generated column "%s"`: {lit}`AS` after a DEFAULT. -/
  | errorInGenerated (name : Identifier)
  /-- {lit}`non-deterministic functions prohibited in generated columns`: a time keyword. -/
  | nondeterministicGenerated
  /-- {lit}`near ")": syntax error`: a list of key terms or key columns with no entry, as in
  {lit}`CREATE INDEX i ON t()` and {lit}`UNIQUE()`. SQLite's grammar needs at least one entry,
  so its parser refuses the text before it resolves a name; SQL text cannot give such a list,
  but a syntax tree that a Lean user builds can. -/
  | emptyKeyList
  /-- {lit}`must have at least one non-generated column`: a table whose columns are all
  generated. -/
  | onlyGeneratedColumns
  /-- {lit}`the "." operator prohibited in generated columns`: a qualified name in the
  expression of a generated column. -/
  | qualifiedGenerated
  /-- {lit}`unknown datatype for %s.%s: "%s"`: a column of a {lit}`STRICT` table whose type is
  none of the six (ADR 0014, slice 6). -/
  | unknownDatatype (table column : Identifier) (type : String)
  /-- {lit}`missing datatype for %s.%s`: a column of a {lit}`STRICT` table without a type. -/
  | missingDatatype (table column : Identifier)
  /-- {lit}`the "." operator prohibited in index expressions`: a qualified name in a key
  term of CREATE INDEX ({lit}`notValidImpl`). -/
  | qualifiedIndexTerm
  /-- {lit}`non-deterministic functions prohibited in index expressions`, or
  {lit}`... in partial index WHERE clauses` when {lit}`filter` holds:
  {lit}`CURRENT_TIME`, {lit}`CURRENT_DATE` or {lit}`CURRENT_TIMESTAMP` in a key term or in
  the filter of CREATE INDEX. -/
  | nondeterministicIndex (filter : Bool)
  /-- {lit}`hex literal too big: %s` (a hexadecimal literal with more than 16 digits). -/
  | hexLiteralTooBig (text : String)
  /-- {lit}`misuse of aggregate function %s()` (an aggregate in {lit}`WHERE`, or one
  aggregate inside another; {lit}`resolveSelectStep`). -/
  | misuseOfAggregate (function : String)
  /-- {lit}`aggregate functions are not allowed in the GROUP BY clause`. -/
  | aggregateInGroupBy
  /-- {lit}`%r ORDER BY term out of range - should be between 1 and %d`: the one-based
  term and the number of result columns ({lit}`resolveOrderGroupBy`). -/
  | orderByOutOfRange (term columns : Nat)
  /-- {lit}`%r GROUP BY term out of range - should be between 1 and %d`. -/
  | groupByOutOfRange (term columns : Nat)
  /-- {lit}`wrong number of arguments to function %s()`, with the function name as
  written ({lit}`resolveExprStep`). -/
  | wrongArgumentCount (function : String)
  /-- {lit}`no such function: %s`, for a name that names no function of the library, as
  written ({lit}`resolveExprStep`; ADR 0015, D1). -/
  | noSuchFunction (function : String)
  /-- {lit}`second argument to likelihood() must be a constant between 0.0 and 1.0`: the
  second argument is no REAL literal of at most 1.0 ({lit}`exprProbability`). -/
  | likelihoodArgument
  /-- {lit}`ambiguous column name: %s`: an unqualified name that names a column of two or
  more sources of a join, as written. -/
  | ambiguousColumn (name : Identifier)
  /-- {lit}`no such table: %s` for {lit}`source.*` with a name that names no source of
  the query, as written. Unlike {lit}`PrepareError.noSuchTable`, it names no catalog
  object. -/
  | noSuchSource (name : Identifier)
  /-- {lit}`at most 64 tables in a join`. -/
  | tooManyTables
  /-- {lit}`RETURNING may not use "TABLE.*" wildcards`: a {lit}`source.*` column in
  {lit}`RETURNING`, for every source name. -/
  | returningSourceStar
  /-- {lit}`cannot join using column %s - column not present in both tables`: a name of
  {lit}`USING` that is not a column of both the left input and the joined table, as
  written. -/
  | joinUsingColumn (name : Identifier)
  /-- {lit}`a NATURAL join may not have an ON or USING clause`. -/
  | naturalJoinCondition
  /-- {lit}`ambiguous reference to %s in USING()`: in a {lit}`FROM` with a right or full
  join, a merged name of which a left table after the first has a column that its own
  join does not merge, as written. -/
  | ambiguousUsingReference (name : Identifier)
  /-- {lit}`ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE constraint`: a
  target whose columns are not the columns of one key of the table. -/
  | conflictTargetMismatch
  /-- {lit}`no tables specified`: {lit}`*` in a {lit}`SELECT` without {lit}`FROM`. -/
  | noTablesSpecified
  /-- {lit}`too many arguments on json_each() - max 2`: a {lit}`json_each` source in
  {lit}`FROM` with three or more arguments. -/
  | tooManyEachArguments
  /-- {lit}`sub-select returns %d columns - expected 1`: a scalar subquery or the subquery of
  {lit}`IN` with another number of result columns, with that number ({lit}`sqlite3SubselectError`;
  in a comparison SQLite reports {lit}`row value misused`, with the same error code). -/
  | subqueryColumns (count : Nat)
  /-- {lit}`HAVING clause on a non-aggregate query`: {lit}`HAVING` in a query without
  {lit}`GROUP BY` and without an aggregate (ADR 0018, D3). -/
  | havingNonAggregate
  /-- {lit}`RAISE() may only be used within a trigger-program`: {lit}`RAISE` in a statement that
  is no trigger's (ADR 0018, D5). -/
  | raiseOutsideTrigger
  /-- {lit}`cannot create trigger on system table`: CREATE TRIGGER on a table whose name begins
  with {lit}`sqlite_` (ADR 0018, D5). -/
  | triggerOnSystemTable
  /-- {lit}`parameters prohibited in CHECK constraints`: a parameter in a CHECK constraint
  (ADR 0019, D1). -/
  | parameterInCheck
  /-- {lit}`parameters prohibited in generated columns`: a parameter in the expression of a
  generated column. -/
  | parameterInGenerated
  /-- {lit}`parameters prohibited in index expressions`, or
  {lit}`... in partial index WHERE clauses` when {lit}`filter` holds: a parameter in a key term
  or in the filter of CREATE INDEX. -/
  | parameterInIndex (filter : Bool)
  /-- {lit}`trigger cannot use variables`: a parameter anywhere in CREATE TRIGGER. -/
  | triggerVariables
  /-- {lit}`SELECTs to the left and right of %s do not have the same number of result columns`:
  two terms of a compound {lit}`SELECT` with a different number of result columns, with the
  operator between them ({lit}`sqlite3SelectWrongNumTermsError`; ADR 0019, D3). -/
  | compoundColumns (operator : CompoundOperator)
  /-- {lit}`%r ORDER BY term does not match any column in the result set`: an {lit}`ORDER BY`
  term of a compound {lit}`SELECT` that names no result column, with the one-based term
  ({lit}`resolveCompoundOrderBy`). -/
  | orderByNoMatch (term : Nat)
  deriving Repr, DecidableEq

/-! The error that {lit}`sqlite3_prepare_v2` reports for a statement (ADR 0013, D8): one that
checks a statement, names a catalog object, or reports an expression error ({lit}`ExprError`). -/

/-- The kind of the object that a rename, addition or drop of a column finds in error ({lit}`PrepareError.dependentObject`). -/
inductive DependentKind where
  /-- A table. -/
  | table
  /-- An index. -/
  | index
  /-- A view. -/
  | view
  /-- A trigger. -/
  | trigger
  deriving Repr, DecidableEq

/-- When a statement finds a stored definition in error ({lit}`PrepareError.dependentObject`): while it
tests the schema before it changes it, or with the definitions after a rename, addition or drop of a column. -/
inductive DependentPhase where
  /-- Before the statement changes anything. -/
  | current
  /-- With the definitions that a rename rewrote. -/
  | afterRename
  /-- With the schema after the drop of a column. -/
  | afterDropColumn
  /-- With a newly added column in the stored table definition. Keep the two checks
  compiled before revalidation because their output names survive failure. -/
  | afterAddColumn (stored quickCheck : Bool)
  deriving Repr, DecidableEq

/-- The words that SQLite adds to the error of a stored definition for the phase of the statement. -/
def DependentPhase.words : DependentPhase → String
  | .current => ""
  | .afterRename => " after rename"
  | .afterDropColumn => " after drop column"
  | .afterAddColumn .. => " after add column"

/-- The errors that {lit}`sqlite3AlterDropColumn` reports before it looks at any other object. The name is the
name of the table or of the column as the message prints it. -/
inductive DropColumnError where
  /-- {lit}`cannot drop column from view "%s"`: the name is the catalog's declared spelling of the view. -/
  | view (name : Identifier)
  /-- {lit}`cannot drop PRIMARY KEY column: "%s"`: the name is the column as the statement writes it. -/
  | primaryKey (column : Identifier)
  /-- {lit}`cannot drop UNIQUE column: "%s"`: the name is the column as the statement writes it. -/
  | unique (column : Identifier)
  /-- {lit}`cannot drop column "%s": no other columns exist`: the name is the column as the statement writes it. -/
  | lastColumn (column : Identifier)
  deriving Repr, DecidableEq

/-- The name that the message of the error prints. -/
def DropColumnError.name : DropColumnError → Identifier
  | .view name | .primaryKey name | .unique name | .lastColumn name => name

/-- An error that {lit}`sqlite3_prepare_v2` reports for a statement in the first
scope. Each constructor names the SQLite message format it corresponds to. This
is a SQLite rule, not a model restriction: SQLite runs the earlier statements and
then stops at this one. -/
inductive PrepareError where
  /-- A database name in a definition or pragma is unknown on this connection. SQLite reports {lit}`unknown database NAME`. -/
  | unknownDatabase (name : Identifier)
  /-- TEMP TABLE and TEMP VIEW reject an explicit owner other than TEMP. SQLite reports {lit}`temporary table name must be unqualified`. -/
  | temporaryQualified
  /-- TEMP TRIGGER rejects any explicit trigger owner. SQLite reports {lit}`temporary trigger may not have qualified name`. -/
  | temporaryTriggerQualified
  /-- Persistent stored SQL refers to another schema. SQLite reports {lit}`KIND NAME cannot reference objects in database SCHEMA`. -/
  | foreignSchema (isView : Bool) (object schema : Identifier)
  /-- {lit}`parameters are not allowed in views`, before name checks at CREATE VIEW. -/
  | viewVariables
  /-- {lit}`table %T already exists` ({lit}`sqlite3StartTable`). -/
  | tableExists (name : Identifier)
  /-- {lit}`view %T already exists` ({lit}`sqlite3StartTable`). -/
  | viewExists (name : Identifier)
  /-- {lit}`there is already an index named %s` ({lit}`sqlite3StartTable`). -/
  | indexNameUsed (name : Identifier)
  /-- {lit}`there is already a table named %s` ({lit}`sqlite3CreateIndex`). -/
  | tableNameUsed (name : Identifier)
  /-- {lit}`index %s already exists` ({lit}`sqlite3CreateIndex`). -/
  | indexExists (name : Identifier)
  /-- {lit}`no such table: %s` ({lit}`sqlite3LocateTable`). -/
  | noSuchTable (name : Identifier)
  /-- {lit}`no such view: %s` ({lit}`sqlite3LocateTable` for DROP VIEW). -/
  | noSuchView (name : Identifier)
  /-- {lit}`use DROP TABLE to delete table %s`: DROP VIEW names a physical table.
  The name keeps the catalog's declared spelling. -/
  | useDropTable (name : Identifier)
  /-- {lit}`use DROP VIEW to delete view %s`: DROP TABLE names a view.
  The name keeps the catalog's declared spelling. -/
  | useDropView (name : Identifier)
  /-- {lit}`no such index: %S` ({lit}`sqlite3DropIndex`). -/
  | noSuchIndex (name : Identifier)
  /-- {lit}`table %s may not be dropped` ({lit}`sqlite3DropTable`), for SQLite's schema
  tables: {lit}`sqlite_master` and {lit}`sqlite_temp_master` under any of their names. -/
  | tableMayNotBeDropped (name : Identifier)
  /-- {lit}`no such table: main.%s` ({lit}`sqlite3LocateTable` of the main schema): with foreign
  keys on, a write processes a foreign key whose parent table, named as the key writes it, does
  not exist (ADR 0018, D4); or CREATE TRIGGER names a table that does not exist, or a trigger's
  statement does when a write prepares it (D5). -/
  | noSuchReferencedTable (name : Identifier)
  /-- {lit}`foreign key mismatch - "%w" referencing "%w"` ({lit}`sqlite3FkLocateIndex`): with
  foreign keys on, a write processes a foreign key, of the child table with the first name,
  whose parent, with the second name as the key writes it, has no primary key or unique index
  on the referenced columns (ADR 0018, D4). -/
  | foreignKeyMismatch (child parent : Identifier)
  /-- {lit}`no such trigger: %S` ({lit}`sqlite3DropTrigger`), for DROP TRIGGER without
  {lit}`IF EXISTS` of a name that no trigger has (ADR 0018, D5). -/
  | noSuchTrigger (name : Identifier)
  /-- {lit}`trigger %T already exists` ({lit}`sqlite3BeginTrigger`), for CREATE TRIGGER without
  {lit}`IF NOT EXISTS` (ADR 0018, D5). -/
  | triggerExists (name : Identifier)
  /-- {lit}`cannot modify %s because it is a view` ({lit}`sqlite3IsReadOnly`): INSERT, UPDATE or
  DELETE of a view that has no INSTEAD OF trigger. The name keeps the catalog's declared spelling. -/
  | viewModify (name : Identifier)
  /-- {lit}`views may not be indexed` ({lit}`sqlite3CreateIndex`). -/
  | viewNotIndexed
  /-- {lit}`Cannot add a column to a view` ({lit}`sqlite3AlterBeginAddColumn`). -/
  | viewAddColumn
  /-- {lit}`there is already another table or index with this name: %s` ({lit}`sqlite3AlterRenameTable`):
  a table, view or index has the new name, also the renamed table itself under another letter case.
  The name is the new name as written. -/
  | renameTargetTaken (name : Identifier)
  /-- {lit}`view %s may not be altered` ({lit}`sqlite3AlterRenameTable`). The name keeps the
  catalog's declared spelling. -/
  | viewNotAltered (name : Identifier)
  /-- {lit}`cannot rename columns of view "%s"` ({lit}`isRealTable` of
  {lit}`sqlite3AlterRenameColumn`). The name keeps the catalog's declared spelling. -/
  | viewColumnsNotRenamed (name : Identifier)
  /-- {lit}`no such column: "%T"` ({lit}`sqlite3AlterRenameColumn`): the table has no column of the
  old name. The text is the token of the statement with its quotes, as SQLite prints it. -/
  | renameNoSuchColumn (token : String)
  /-- {lit}`cannot create BEFORE trigger on view: %S` or {lit}`cannot create AFTER trigger on view: %S`
  ({lit}`sqlite3BeginTrigger`): a view takes only INSTEAD OF triggers. The flag is true for BEFORE.
  The name is the name as written. -/
  | viewTrigger (before : Bool) (name : Identifier)
  /-- A refusal of ALTER TABLE DROP COLUMN ({name}`DropColumnError`). -/
  | dropColumn (error : DropColumnError)
  /-- {lit}`error in view %s: %s`, {lit}`error in view %s after rename: %s`, {lit}`error in view %s after drop column: %s`
  and the same for a table, an index or a trigger: a rename, addition or drop of a column finds that an object no longer
  resolves, before the change or with the changed definitions ({name}`DependentPhase`). SQLite reports it while the
  statement runs, and the statement changes nothing, as a prepare error does. The error is the one that the
  definition of the object gives. -/
  | dependentObject (kind : DependentKind) (name : Identifier) (phase : DependentPhase) (error : PrepareError)
  /-- An error that names no catalog object ({name}`ExprError`). -/
  | expression (error : ExprError)
  deriving Repr, DecidableEq

/-- Whether SQLite reports the error while the statement runs ({lit}`sqlite3_step`) and not in
{lit}`sqlite3_prepare_v2`: an error found when rechecking a dependent object
({name}`PrepareError.dependentObject`), because SQLite rewrites the stored definitions with an SQL function
of the statement. The statement changes nothing in both cases. For example,
{lean}`(PrepareError.noSuchTable (Identifier.ofString "t")).reportedWhileRunning` is false. -/
def PrepareError.reportedWhileRunning : PrepareError → Bool
  | .dependentObject .. => true
  | .unknownDatabase _ | .temporaryQualified | .temporaryTriggerQualified | .foreignSchema ..
  | .viewVariables | .tableExists _ | .viewExists _ | .indexNameUsed _ | .tableNameUsed _
  | .indexExists _ | .noSuchTable _ | .noSuchView _ | .useDropTable _ | .useDropView _
  | .noSuchIndex _ | .tableMayNotBeDropped _ | .noSuchReferencedTable _ | .foreignKeyMismatch ..
  | .noSuchTrigger _ | .triggerExists _ | .viewModify _ | .viewNotIndexed | .viewAddColumn | .viewTrigger ..
  | .renameTargetTaken _ | .viewNotAltered _ | .viewColumnsNotRenamed _ | .renameNoSuchColumn _ | .dropColumn _
  | .expression _ => false

/-! Which errors of a view's query SQLite reports while it reads the columns of the view. -/

/-- For every error of a {lit}`WITH` definition, whether SQLite reports it while it prepares
the query for the columns of a view. A duplicate name, a cycle, a column list of the wrong
width and a call with arguments are found while the query is prepared. A recursive term that
repeats its reference or holds an aggregate is found only when the statement runs the query. -/
def CommonTableError.seenWhenViewRead : CommonTableError → Bool
  | .duplicate _ | .circular _ | .columns .. | .functionCall _ => true
  | .repeatedTable _ | .repeatedReference _ | .recursiveAggregate => false

/-- How SQLite treats an error of a view's query when it reads the columns of the view. -/
inductive ViewReadClass where
  /-- SQLite reports the error while it reads the columns. -/
  | found
  /-- A column that the model cannot find. SQLite reports it while it reads the columns, but a
  trigger program can supply a {lit}`new.a` or {lit}`old.a` column that the plain read lacks. -/
  | column
  /-- SQLite finds the error only when a statement runs the view, or the model cannot tell. -/
  | later
  /-- The width check of the explicit name list of the named view, which the read does not make. -/
  | width (view : Identifier)

/-- For every prepare error of a query, how SQLite treats it while it reads the columns of a
view that has the query (the pass that {lit}`PRAGMA table_info` and the write to a view make).
Name resolution, the width of compound terms, ORDER BY and GROUP BY terms, join columns, the
arguments of a function and the view cycle are found at once. A subquery of the wrong width, an
aggregate in the wrong place, a table function with too many arguments and the errors of other
statements are not found by that pass, and a model that cannot tell leaves the question open
({lit}`view-body-check`). Each case that is not {name}`ViewReadClass.later` was compared with
SQLite 3.51.0, and the errors that no view query can give are {name}`ViewReadClass.later`. -/
def ExprError.viewReadClass : ExprError → ViewReadClass
  | .commonTable error => if error.seenWhenViewRead then .found else .later
  | .view (.columns name _ _) => .width name
  | .noSuchColumn _ => .column
  | .view (.circular _) | .view (.functionCall _) | .aggregateInGroupBy
  | .orderByOutOfRange .. | .groupByOutOfRange .. | .wrongArgumentCount _ | .noSuchFunction _
  | .likelihoodArgument | .ambiguousColumn _ | .noSuchSource _ | .joinUsingColumn _
  | .naturalJoinCondition | .noTablesSpecified | .havingNonAggregate | .compoundColumns _
  | .orderByNoMatch _ => .found
  | .misuseOfAggregate _ | .hexLiteralTooBig _ | .tooManyTables | .tooManyEachArguments
  | .subqueryColumns _ | .ambiguousUsingReference _ | .raiseOutsideTrigger => .later
  | .reservedName _ | .tooManyColumns _ | .duplicateColumn _ | .multiplePrimaryKeys _
  | .defaultNotConstant _ | .tableHasNoColumn .. | .valueCount .. | .valuesForColumns ..
  | .valuesDiffer | .tableMayNotBeAltered _ | .tableMayNotBeIndexed _ | .cannotAddPrimaryKey | .autoIncrementKey | .autoIncrementWithoutRowid
  | .primaryKeyMissing _ | .cannotAddUnique | .conflictingAlgorithms | .noSuchCollation _
  | .foreignKeyOneColumn .. | .foreignKeyColumnCount | .unknownForeignKeyColumn _
  | .insertGenerated _ | .updateGenerated _ | .generatedInPrimaryKey | .defaultOnGenerated
  | .errorInGenerated _ | .nondeterministicGenerated | .emptyKeyList | .onlyGeneratedColumns
  | .qualifiedGenerated | .unknownDatatype .. | .missingDatatype .. | .qualifiedIndexTerm
  | .nondeterministicIndex _ | .returningSourceStar | .conflictTargetMismatch
  | .triggerOnSystemTable | .parameterInCheck | .parameterInGenerated | .parameterInIndex _
  | .triggerVariables => .later

end Belay.Sqlite.Model
