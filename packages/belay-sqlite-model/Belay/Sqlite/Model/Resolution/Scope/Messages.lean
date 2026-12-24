module

public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import all Init.Data.Repr -- shake: keep (Verso evaluates Nat.repr in ordinal examples)

public section

set_option doc.verso true

/-! SQLite preparation errors specific to WITH definitions. These are SQL errors;
valid recursive queries instead reach the model's recursion restriction. -/

namespace Belay.Sqlite.Model

/-- The CTE name in an error, for placement of its diagnostic in SQL text.
The recursive-aggregate error has no named operand and returns none. -/
def CommonTableError.name : CommonTableError → Option Identifier
  | .duplicate name | .circular name | .columns name _ _ | .repeatedTable name
  | .repeatedReference name | .functionCall name => some name
  | .recursiveAggregate => none

/-- The message SQLite gives for an invalid WITH definition. -/
def CommonTableError.message : CommonTableError → String
  | .duplicate name => s!"duplicate WITH table name: {name}"
  | .circular name => s!"circular reference: {name}"
  | .columns name values count => s!"table {name} has {values} values for {count} columns"
  | .repeatedTable name => s!"multiple references to recursive table: {name}"
  | .repeatedReference name => s!"multiple recursive references: {name}"
  | .recursiveAggregate => "recursive aggregate queries not supported"
  | .functionCall name => s!"'{name}' is not a function"

/-! SQLite errors when a query uses a stored view definition. Creation can retain
an unresolved body; these checks happen when a later statement expands it. -/

/-- The view name carried by an error, for placement of the SQL diagnostic. -/
def ViewError.name : ViewError → Identifier
  | .circular name | .columns name _ _ | .functionCall name => name

/-- SQLite's message for a failed view expansion or a view used as a function. -/
def ViewError.message : ViewError → String
  | .circular name => s!"view {name} is circularly defined"
  | .columns name expected actual => s!"expected {expected} columns for '{name}' but got {actual}"
  | .functionCall name => s!"'{name}' is not a function"

/-! The name that a prepare error is about, so that a tool can show the error at that name in
the SQL text. A prepare error has no path to a node, as a model restriction has; it has only the
names in its message. -/

/-- The name in the message of the error that the text of the statement writes, or
{lean}`(none : Option Identifier)` when the message has no such name. A qualified column
is one name with a dot, as {name}`ExprError.noSuchColumn` keeps it. For example
{assert}`(ExprError.tableHasNoColumn (name! "t") (name! "zz")).name? = some (name! "zz")`.
A name with a schema, such as {lit}`main.t.a` in {lit}`ambiguous column name: main.t.a`, is one
name with two dots, which the text seldom writes, so a tool then shows the error at the
statement. A function name is the name as written, and so is the text of a hexadecimal
literal. -/
def ExprError.name? : ExprError → Option Identifier
  | .commonTable error => error.name
  | .view error => some error.name
  | .reservedName name | .tooManyColumns name | .duplicateColumn name | .multiplePrimaryKeys name
  | .defaultNotConstant name | .tableHasNoColumn _ name | .valueCount name _ _
  | .tableMayNotBeAltered name | .tableMayNotBeIndexed name | .primaryKeyMissing name
  | .noSuchColumn name | .noSuchCollation name | .foreignKeyOneColumn name _
  | .unknownForeignKeyColumn name | .insertGenerated name | .updateGenerated name
  | .errorInGenerated name | .unknownDatatype _ name _ | .missingDatatype _ name
  | .ambiguousColumn name | .noSuchSource name | .joinUsingColumn name
  | .ambiguousUsingReference name => some name
  | .hexLiteralTooBig text | .misuseOfAggregate text | .wrongArgumentCount text
  | .noSuchFunction text => some (Identifier.ofString text)
  | .valuesForColumns _ _ | .valuesDiffer | .cannotAddPrimaryKey | .autoIncrementKey | .autoIncrementWithoutRowid | .cannotAddUnique
  | .conflictingAlgorithms | .foreignKeyColumnCount | .generatedInPrimaryKey | .defaultOnGenerated
  | .nondeterministicGenerated | .emptyKeyList | .onlyGeneratedColumns | .qualifiedGenerated | .qualifiedIndexTerm
  | .nondeterministicIndex _ | .aggregateInGroupBy | .orderByOutOfRange _ _ | .groupByOutOfRange _ _
  | .likelihoodArgument | .tooManyTables | .returningSourceStar | .naturalJoinCondition
  | .conflictTargetMismatch | .noTablesSpecified | .tooManyEachArguments | .subqueryColumns _
  | .havingNonAggregate | .raiseOutsideTrigger | .triggerOnSystemTable | .parameterInCheck
  | .parameterInGenerated | .parameterInIndex _ | .triggerVariables | .compoundColumns _
  | .orderByNoMatch _ => none

/-- The name in the message of the prepare error ({name}`ExprError.name?` for an error that
names no catalog object). For a foreign key mismatch it is the child table, which the write
names. The name can be absent from the statement's text, for example the parent table of a
foreign key; a tool then shows the error at the statement. For example
{assert}`(PrepareError.noSuchTable (name! "u")).name? = some (name! "u")`. -/
def PrepareError.name? : PrepareError → Option Identifier
  | .unknownDatabase name | .foreignSchema _ _ name => some name
  | .temporaryQualified | .temporaryTriggerQualified => none
  | .viewVariables | .viewNotIndexed | .viewAddColumn | .renameNoSuchColumn _ => none
  | .tableExists name | .viewExists name | .indexNameUsed name | .tableNameUsed name | .indexExists name
  | .noSuchTable name | .noSuchView name | .useDropTable name | .useDropView name
  | .noSuchIndex name | .tableMayNotBeDropped name
  | .noSuchReferencedTable name | .foreignKeyMismatch name _ | .noSuchTrigger name
  | .triggerExists name | .viewModify name | .viewTrigger _ name | .renameTargetTaken name
  | .viewNotAltered name | .viewColumnsNotRenamed name | .dependentObject _ name _ _ => some name
  | .dropColumn error => some error.name
  | .expression error => error.name?

/-! The text of SQLite's prepare errors. Each message fills the format that the
constructor of {name}`Belay.Sqlite.Model.PrepareError` or {name}`Belay.Sqlite.Model.ExprError` names with its arguments. Names
appear as written in the statement, as SQLite prints them. -/

/-- An ordinal as SQLite's {lit}`%r` format writes it: {assert}`ordinal 1 = "1st"`,
{assert}`ordinal 12 = "12th"`, {assert}`ordinal 23 = "23rd"`. -/
def ordinal (number : Nat) : String :=
  let suffix := if number % 100 / 10 == 1 then "th" else match number % 10 with
    | 1 => "st" | 2 => "nd" | 3 => "rd" | _ => "th"
  s!"{number}{suffix}"

/-- SQLite's message for an error that names no catalog object, for example
{lit}`no such column: a`. -/
def ExprError.message : ExprError → String
  | .commonTable error => error.message
  | .view error => error.message
  | .reservedName name => s!"object name reserved for internal use: {name}"
  | .tooManyColumns table => s!"too many columns on {table}"
  | .duplicateColumn column => s!"duplicate column name: {column}"
  | .multiplePrimaryKeys table => s!"table \"{table}\" has more than one primary key"
  | .defaultNotConstant column => s!"default value of column [{column}] is not constant"
  | .tableHasNoColumn table column => s!"table {table} has no column named {column}"
  | .valueCount table columns values => s!"table {table} has {columns} columns but {values} values were supplied"
  | .valuesForColumns values columns => s!"{values} values for {columns} columns"
  | .valuesDiffer => "all VALUES must have the same number of terms"
  | .tableMayNotBeAltered name => s!"table {name} may not be altered"
  | .tableMayNotBeIndexed name => s!"table {name} may not be indexed"
  | .autoIncrementKey => "AUTOINCREMENT is only allowed on an INTEGER PRIMARY KEY"
  | .autoIncrementWithoutRowid => "AUTOINCREMENT not allowed on WITHOUT ROWID tables"
  | .cannotAddPrimaryKey => "Cannot add a PRIMARY KEY column"
  | .primaryKeyMissing table => s!"PRIMARY KEY missing on table {table}"
  | .cannotAddUnique => "Cannot add a UNIQUE column"
  | .conflictingAlgorithms => "conflicting ON CONFLICT clauses specified"
  | .noSuchColumn name => s!"no such column: {name}"
  | .noSuchCollation name => s!"no such collation sequence: {name}"
  | .foreignKeyOneColumn column table => s!"foreign key on {column} should reference only one column of table {table}"
  | .foreignKeyColumnCount => "number of columns in foreign key does not match the number of columns in the referenced table"
  | .unknownForeignKeyColumn name => s!"unknown column \"{name}\" in foreign key definition"
  | .insertGenerated name => s!"cannot INSERT into generated column \"{name}\""
  | .updateGenerated name => s!"cannot UPDATE generated column \"{name}\""
  | .generatedInPrimaryKey => "generated columns cannot be part of the PRIMARY KEY"
  | .defaultOnGenerated => "cannot use DEFAULT on a generated column"
  | .errorInGenerated name => s!"error in generated column \"{name}\""
  | .nondeterministicGenerated => "non-deterministic functions prohibited in generated columns"
  | .emptyKeyList => "near \")\": syntax error"
  | .onlyGeneratedColumns => "must have at least one non-generated column"
  | .qualifiedGenerated => "the \".\" operator prohibited in generated columns"
  | .unknownDatatype table column type => s!"unknown datatype for {table}.{column}: \"{type}\""
  | .missingDatatype table column => s!"missing datatype for {table}.{column}"
  | .qualifiedIndexTerm => "the \".\" operator prohibited in index expressions"
  | .nondeterministicIndex filter =>
    "non-deterministic functions prohibited in " ++ (if filter then "partial index WHERE clauses" else "index expressions")
  | .hexLiteralTooBig text => s!"hex literal too big: {text}"
  | .misuseOfAggregate function => s!"misuse of aggregate function {function}()"
  | .aggregateInGroupBy => "aggregate functions are not allowed in the GROUP BY clause"
  | .orderByOutOfRange term columns => s!"{ordinal term} ORDER BY term out of range - should be between 1 and {columns}"
  | .orderByNoMatch term => s!"{ordinal term} ORDER BY term does not match any column in the result set"
  | .compoundColumns operator =>
    s!"SELECTs to the left and right of {operator.keywords} do not have the same number of result columns"
  | .groupByOutOfRange term columns => s!"{ordinal term} GROUP BY term out of range - should be between 1 and {columns}"
  | .wrongArgumentCount function => s!"wrong number of arguments to function {function}()"
  | .noSuchFunction function => s!"no such function: {function}"
  | .likelihoodArgument => "second argument to likelihood() must be a constant between 0.0 and 1.0"
  | .ambiguousColumn name => s!"ambiguous column name: {name}"
  | .noSuchSource name => s!"no such table: {name}"
  | .tooManyTables => "at most 64 tables in a join"
  | .returningSourceStar => "RETURNING may not use \"TABLE.*\" wildcards"
  | .joinUsingColumn name => s!"cannot join using column {name} - column not present in both tables"
  | .naturalJoinCondition => "a NATURAL join may not have an ON or USING clause"
  | .ambiguousUsingReference name => s!"ambiguous reference to {name} in USING()"
  | .conflictTargetMismatch => "ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE constraint"
  | .noTablesSpecified => "no tables specified"
  | .tooManyEachArguments => "too many arguments on json_each() - max 2"
  | .subqueryColumns count => s!"sub-select returns {count} columns - expected 1"
  | .havingNonAggregate => "HAVING clause on a non-aggregate query"
  | .raiseOutsideTrigger => "RAISE() may only be used within a trigger-program"
  | .triggerOnSystemTable => "cannot create trigger on system table"
  | .parameterInCheck => "parameters prohibited in CHECK constraints"
  | .parameterInGenerated => "parameters prohibited in generated columns"
  | .parameterInIndex filter =>
    "parameters prohibited in " ++ (if filter then "partial index WHERE clauses" else "index expressions")
  | .triggerVariables => "trigger cannot use variables"

/-- A name as SQLite's {lit}`%w` writes it inside double quotes: each double quote doubled. -/
def quotedName (name : Identifier) : String :=
  String.join ((toString name).toList.map fun character => if character == '"' then "\"\"" else character.toString)

/-- SQLite's message for a prepare error, for example {lit}`no such table: t`. -/
def PrepareError.message : PrepareError → String
  | .unknownDatabase name => s!"unknown database {name}"
  | .temporaryQualified => "temporary table name must be unqualified"
  | .temporaryTriggerQualified => "temporary trigger may not have qualified name"
  | .foreignSchema isView object schema =>
    let kind := if isView then "view" else "trigger"
    s!"{kind} {object} cannot reference objects in database {schema}"
  | .viewVariables => "parameters are not allowed in views"
  | .tableExists name => s!"table {name} already exists"
  | .viewExists name => s!"view {name} already exists"
  | .indexNameUsed name => s!"there is already an index named {name}"
  | .tableNameUsed name => s!"there is already a table named {name}"
  | .indexExists name => s!"index {name} already exists"
  | .noSuchTable name => s!"no such table: {name}"
  | .noSuchView name => s!"no such view: {name}"
  | .useDropTable name => s!"use DROP TABLE to delete table {name}"
  | .useDropView name => s!"use DROP VIEW to delete view {name}"
  | .noSuchIndex name => s!"no such index: {name}"
  | .tableMayNotBeDropped name => s!"table {name} may not be dropped"
  | .noSuchReferencedTable name => s!"no such table: main.{name}"
  | .noSuchTrigger name => s!"no such trigger: {name}"
  | .triggerExists name => s!"trigger {name} already exists"
  | .foreignKeyMismatch child parent =>
    s!"foreign key mismatch - \"{quotedName child}\" referencing \"{quotedName parent}\""
  | .viewModify name => s!"cannot modify {name} because it is a view"
  | .viewNotIndexed => "views may not be indexed"
  | .viewAddColumn => "Cannot add a column to a view"
  | .renameTargetTaken name => s!"there is already another table or index with this name: {name}"
  | .viewNotAltered name => s!"view {name} may not be altered"
  | .viewColumnsNotRenamed name => s!"cannot rename columns of view \"{name}\""
  | .renameNoSuchColumn token => s!"no such column: \"{token}\""
  | .viewTrigger before name =>
    s!"cannot create {if before then "BEFORE" else "AFTER"} trigger on view: {name}"
  | .dropColumn (.view name) => s!"cannot drop column from view \"{name}\""
  | .dropColumn (.primaryKey column) => s!"cannot drop PRIMARY KEY column: \"{column}\""
  | .dropColumn (.unique column) => s!"cannot drop UNIQUE column: \"{column}\""
  | .dropColumn (.lastColumn column) => s!"cannot drop column \"{column}\": no other columns exist"
  | .dependentObject kind name phase error =>
    let word := match kind with
      | .table => "table"
      | .index => "index"
      | .view => "view"
      | .trigger => "trigger"
    s!"error in {word} {name}{phase.words}: {error.message}"
  | .expression error => error.message

end Belay.Sqlite.Model
