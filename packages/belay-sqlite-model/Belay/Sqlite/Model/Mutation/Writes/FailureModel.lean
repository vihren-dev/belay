module

public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Mutation.Writes.RowMutation
import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! The NOT NULL and {lit}`STRICT` failures of the rows of a table, in the groups in which SQLite
checks them (SQLite 3.51, measured with the {lit}`sqlite3` shell):

* the early type check, only in a table with a generated column: the types of the ordinary
  columns, then those of the {lit}`VIRTUAL` columns;
* NOT NULL: the ordinary columns, then the generated columns;
* the late type check: the types of the {lit}`STORED` columns in a table with a generated column,
  and of every column in another table.

In each group the order is the column order. The late type check comes just before CHECK when the
write runs a CHECK constraint, and after the rowid check, before the unique keys, when it runs
none. An INSERT runs every CHECK constraint; an UPDATE runs those that
read a column that it changes ({lit}`CatalogTable.updateRunsChecks`). -/

namespace Belay.Sqlite.Model

/-- One failure of a table that a write checks. For example, a NULL in the second column, which
is NOT NULL, is {lean}`TableFailure.notNull 1`. -/
inductive TableFailure where
  /-- The NOT NULL column at the position holds NULL. -/
  | notNull (column : Nat)
  /-- The value does not fit the type of the {lit}`STRICT` column at the position. -/
  | strictType (column : Nat) (value : Value)
  /-- The CHECK constraint with the label is false for a row. -/
  | check (label : String)
  /-- Two rows have the same rowid. -/
  | rowid
  /-- Two rows conflict on each unique key at the positions (in the list of the keys). -/
  | keys (failing : List Nat)
  deriving Repr, DecidableEq

/-- How a column gets its value: from the write, or generated {lit}`VIRTUAL` or {lit}`STORED`. -/
inductive ColumnKind where
  /-- A column that is not generated. -/
  | ordinary
  /-- A generated {lit}`VIRTUAL` column. -/
  | virtual
  /-- A generated {lit}`STORED` column. -/
  | stored
  deriving Repr, DecidableEq

/-- The kind of the column: ordinary, {lit}`VIRTUAL` or {lit}`STORED`. -/
def CatalogColumn.kind (column : CatalogColumn) : ColumnKind :=
  match column.generated with
  | none => .ordinary
  | some generated => if generated.stored then .stored else .virtual

/-- Whether the table has a generated column. -/
def CatalogTable.hasGenerated (shape : CatalogTable) : Bool := shape.columns.any (·.generated.isSome)

/-- Whether the table has a CHECK constraint ({name}`CatalogTable.allChecks`). -/
def CatalogTable.hasChecks (shape : CatalogTable) : Bool := !shape.allChecks.isEmpty

/-- Whether an UPDATE of the assigned positions runs a CHECK constraint of the table. SQLite runs
only the CHECK constraints that read a changed column ({name}`CatalogTable.changedColumns`), so a
constant CHECK does not run (SQLite 3.51, measured with the {lit}`sqlite3` shell). -/
def CatalogTable.updateRunsChecks (shape : CatalogTable) (assigned : List Nat) : Bool :=
  let changed := shape.changedColumns assigned
  shape.allChecks.any fun check => changed.any check.condition.readsColumn

namespace LiteralData

/-- The first column of a {lit}`STRICT` table, in column order, whose cell does not fit its type
({name}`StrictType.fits`), with the cell; none when every cell fits. -/
def strictColumn (shape : CatalogTable) (row : Row) : Option (Nat × Value) :=
  ((shape.columns.zip row.values).zipIdx.find? fun ((column, value), _) =>
    !column.strictType.all (·.fits value)).map fun ((_, value), position) => (position, value)

/-- The NOT NULL failure of each row, among the columns that pass {lit}`keep`: the first such NOT
NULL column that holds NULL, at its position in the table. -/
def nullFailuresWhere (keep : CatalogColumn → Bool) (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => ((table.shape.columns.zip row.values).findIdx? fun (column, value) =>
    keep column && (column.notNull && value == .null)).map .notNull

/-- The {lit}`STRICT` failure of each row among the columns of the kind: the first such column
whose cell does not fit its type, at its position in the table, with the cell. -/
def strictFailuresOf (kind : ColumnKind) (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => (((table.shape.columns.zip row.values).zipIdx.find? fun ((column, value), _) =>
    column.kind == kind && !column.strictType.all (·.fits value)).map fun ((_, value), position) => (position, value)).map
      fun (column, value) => .strictType column value

/-- The type failures that SQLite finds before NOT NULL: in a table with a generated column, those
of the ordinary columns, then those of the {lit}`VIRTUAL` columns; none in another table. -/
def earlyTypeFailures (table : Table) : List TableFailure :=
  if table.shape.hasGenerated then strictFailuresOf .ordinary table ++ strictFailuresOf .virtual table else []

/-- The type failures of SQLite's late type check: in a table with a generated column, those of the
{lit}`STORED` columns; in another table, those of every column, which are all ordinary. -/
def lateTypeFailures (table : Table) : List TableFailure :=
  if table.shape.hasGenerated then strictFailuresOf .stored table
  else strictFailuresOf .ordinary table ++ strictFailuresOf .virtual table ++ strictFailuresOf .stored table

/-- The NOT NULL failures: those of the ordinary columns, then those of the generated columns. -/
def notNullFailures (table : Table) : List TableFailure :=
  nullFailuresWhere (·.kind == .ordinary) table ++ nullFailuresWhere (!·.kind == .ordinary) table

/-- The NOT NULL failure of each row over every column ({name}`nullColumn`). -/
def allNullFailures (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => (nullColumn table.shape.columns row.values).map .notNull

/-- The {lit}`STRICT` failure of each row over every column ({name}`strictColumn`). -/
def allStrictFailures (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => (strictColumn table.shape row).map fun (column, value) => .strictType column value

end LiteralData

/-! The constraints that SQLite may name for a failure, and SQLite 3.51's message for each,
measured with the {lit}`sqlite3` shell. The messages come from the catalog: the names of tables,
columns and indexes as written, the labels of CHECK constraints, and the order of the keys. -/

/-- One constraint that SQLite may name in its message. For example, a NULL in the NOT NULL
column 1 of the table at catalog position 0 is {lean}`ConstraintFailure.row 0 (.notNull 1)`. -/
inductive ConstraintFailure where
  /-- A failure of the table at the catalog position that is not a unique key. -/
  | row (table : Nat) (failure : TableFailure)
  /-- The unique key at the position in {name}`Catalog.uniqueKeys` of the table at the catalog
  position. -/
  | key (table : Nat) (index : Nat)
  /-- The index of a {lit}`CREATE UNIQUE INDEX` with the name, which the rows of its table fail.
  The index is not in the catalog, because the statement fails. -/
  | uniqueIndex (name : Identifier) (index : CatalogIndex)
  deriving Repr, DecidableEq

/-- The name of the storage class of a value in SQLite's message about a {lit}`STRICT` column;
an integer is {lit}`INT`. {assert}`(Value.integer 1).className = "INT"`. -/
def Value.className : Value → String
  | .null => "NULL" | .integer _ => "INT" | .real _ => "REAL" | .text _ => "TEXT" | .blob _ => "BLOB"

/-- The name of the catalog object at the position as written, empty for no object. -/
def Catalog.objectName (catalog : Catalog) (position : Nat) : String :=
  (catalog[position]?.map (toString ·.name)).getD ""

/-- A column as SQLite names it in a message: the table name, a dot and the column name, both as
written, for example {lit}`invoices.customer`. -/
def Catalog.columnText (catalog : Catalog) (table : Nat) (shape : CatalogTable) (column : Nat) : String :=
  s!"{catalog.objectName table}.{(shape.columns[column]?.map (toString ·.name)).getD ""}"

/-- SQLite's message for a key that fails: {lit}`UNIQUE constraint failed: ` and the columns of
the key in key order ({name}`Catalog.columnText`), separated by {lit}`, `; or, when a term of the
key is an expression, {lit}`index '` with the name of the index and {lit}`'`. -/
def Catalog.keyText (catalog : Catalog) (table : Nat) (shape : CatalogTable) (indexName : String) (key : UniqueKey) :
    String :=
  "UNIQUE constraint failed: " ++
    match key.terms.mapM (fun term => match term.term with | .column position => some position | .expression _ => none) with
    | some positions => ", ".intercalate (positions.map (catalog.columnText table shape))
    | none => s!"index '{indexName}'"

/-- SQLite's message for the constraint, from the catalog:

* NOT NULL: {lit}`NOT NULL constraint failed: t.c`;
* a {lit}`STRICT` type: {lit}`cannot store TEXT value in INT column t.c`;
* CHECK: {lit}`CHECK constraint failed: ` and the label;
* a repeated rowid: {lit}`UNIQUE constraint failed: t.rowid`;
* a key: {name}`Catalog.keyText`.

A table or key that is not in the catalog gives empty names. -/
def ConstraintFailure.message (catalog : Catalog) : ConstraintFailure → String
  | .uniqueIndex name index => catalog.keyText index.table ((catalog.tableAt index.table).getD { columns := [] })
      (toString name) index.uniqueKey
  | .key table position =>
    let shape := (catalog.tableAt table).getD { columns := [] }
    let indexName := match (catalog.keySources table shape)[position]? with
      | some (.index place) => catalog.objectName place
      | some .primaryKey | some (.unique _) | none => ""
    (((catalog.uniqueKeys table shape)[position]?).map (catalog.keyText table shape indexName)).getD
      "UNIQUE constraint failed"
  | .row table failure =>
    let shape := (catalog.tableAt table).getD { columns := [] }
    match failure with
    | .notNull column => s!"NOT NULL constraint failed: {catalog.columnText table shape column}"
    | .strictType column value =>
      let type := ((shape.columns[column]?).bind (·.strictType)).map StrictType.name |>.getD ""
      s!"cannot store {value.className} value in {type} column {catalog.columnText table shape column}"
    | .check label => s!"CHECK constraint failed: {label}"
    | .rowid => s!"UNIQUE constraint failed: {catalog.objectName table}.rowid"
    | .keys _ => "UNIQUE constraint failed"

/-- The constraints that SQLite may name for one failure of the table at the position: for keys,
those of {name}`keyCandidates`; for a repeated rowid, the PRIMARY KEY when the table has a rowid
alias; otherwise the failure itself. -/
def Catalog.keyedCandidates (catalog : Catalog) (table : Nat) : TableFailure → List ConstraintFailure
  | .keys failing =>
    let shape := (catalog.tableAt table).getD { columns := [] }
    (keyCandidates (catalog.keySources table shape) shape failing).map (.key table)
  | .rowid =>
    let shape := (catalog.tableAt table).getD { columns := [] }
    if shape.rowidAlias.isSome && !shape.primaryKey.isEmpty then [.key table 0] else [.row table .rowid]
  | failure@(.notNull _) | failure@(.strictType _ _) | failure@(.check _) => [.row table failure]

/-- The constraints that SQLite may name for one failure of the table at the position
({name}`Catalog.keyedCandidates`), or the failure itself when that list is empty. -/
def Catalog.candidates (catalog : Catalog) (table : Nat) (failure : TableFailure) : List ConstraintFailure :=
  match catalog.keyedCandidates table failure with
  | [] => [.row table failure]
  | found@(_ :: _) => found

/-- What SQLite's choice among several candidates may depend on, which the model does not keep.
The choice does not always depend on it: SQLite can name the same constraint for every place or
order. -/
inductive CandidateReason where
  /-- The place of the PRIMARY KEY among the UNIQUE constraints in {lit}`CREATE TABLE`. -/
  | primaryKeyPlace
  /-- The order in which an UPDATE visits its rows, which SQLite's query planner chooses. -/
  | rowOrder
  deriving Repr, DecidableEq

/-- The text of the reason in a message. -/
def CandidateReason.text : CandidateReason → String
  | .primaryKeyPlace => "the place of the PRIMARY KEY among the UNIQUE constraints"
  | .rowOrder => "the order in which the UPDATE visits the rows"

/-- The constraints that SQLite may name for a statement that fails, and what the choice may
depend on when there are several. -/
structure ConstraintReport where
  /-- The constraints, one of which SQLite names. -/
  candidates : List ConstraintFailure
  /-- What SQLite's choice may depend on when there are several candidates. -/
  reason : CandidateReason := .primaryKeyPlace
  deriving Repr

/-- The message of a report whose list of candidates is empty. The model gives one for every
plain write that fails with a constraint error ({lit}`failingConstraints_ne_nil`), so this text
names a defect. -/
def noCandidateMessage : String :=
  "constraint failed, and the model names no constraint for it. This is a defect of the model; " ++
    "report the SQL text to the maintainers of the model"

/-- The message of the report: SQLite's message when all candidates give one text, and otherwise
each text and what SQLite's choice depends on. For example, for the two keys of a table
{lit}`u(a, b, UNIQUE(a), PRIMARY KEY(b))` it is {lit}`a constraint failed, and SQLite names one of
these: "UNIQUE constraint failed: u.a" or "UNIQUE constraint failed: u.b". Which one may depend on
the place of the PRIMARY KEY among the UNIQUE constraints, which the model does not keep`. -/
def ConstraintReport.message (catalog : Catalog) (report : ConstraintReport) : String :=
  match (report.candidates.map (·.message catalog)).eraseDups with
  | [] => noCandidateMessage
  | [one] => one
  | several@(_ :: _ :: _) =>
    "a constraint failed, and SQLite names one of these: " ++
      " or ".intercalate (several.map fun text => s!"\"{text}\"") ++
      s!". Which one may depend on {report.reason.text}, which the model does not keep"

/-! What fails in a table that a write checks, read off the checks of
{name}`Belay.Sqlite.Model.LiteralData.constraints` and
{name}`Belay.Sqlite.Model.LiteralData.rowidsDistinct`, so that a message can name the
constraint. The failures are in SQLite's order of checks for one row (SQLite 3.51, measured with
the {lit}`sqlite3` shell): the early types and NOT NULL, the late types when the write runs a CHECK
constraint, CHECK, the rowid, the late types when the write runs no CHECK constraint, and the unique keys. -/

namespace LiteralData

/-- The first CHECK constraint of the table, in the order of {name}`CatalogTable.allChecks`, that
the row fails ({name}`checkHolds`); none when the row passes them all. -/
def failingCheck (shape : CatalogTable) (row : Row) : Option CheckConstraint :=
  shape.allChecks.find? fun check => !checkHolds row check

/-- The positions of the keys on which two rows of the table conflict ({name}`uniqueRows`), in
the order of the keys. -/
def failingKeys (keys : List UniqueKey) (table : Table) : List Nat :=
  (keys.zipIdx.filter fun (key, _) => !uniqueRows key table.rows).map (·.2)

/-- The failures that SQLite finds before the rowid check, in its order: the early types
({name}`earlyTypeFailures`), NOT NULL ({name}`notNullFailures`), the late types
({name}`lateTypeFailures`) when {lit}`lateFirst` is {lean}`true`, and the CHECK constraint of each
row ({name}`failingCheck`). {lit}`lateFirst` says whether the write runs a CHECK constraint
({name}`CatalogTable.hasChecks` for an INSERT, {name}`CatalogTable.updateRunsChecks` for an
UPDATE). -/
def beforeRowidFailures (lateFirst : Bool) (table : Table) : List TableFailure :=
  earlyTypeFailures table ++ notNullFailures table ++ (if lateFirst then lateTypeFailures table else []) ++
  table.rows.filterMap (fun row => (failingCheck table.shape row).map (.check ·.label))

/-- The failures that SQLite finds after the rowid check and before the keys: the late types
({name}`lateTypeFailures`) when {lit}`lateFirst` is {lean}`false`. -/
def afterRowidFailures (lateFirst : Bool) (table : Table) : List TableFailure :=
  if lateFirst then [] else lateTypeFailures table

/-- Every failure of the table, in SQLite's order: {name}`beforeRowidFailures`, a repeated rowid
({name}`rowidsDistinct`), {name}`afterRowidFailures`, and the keys that fail
({name}`failingKeys`), if any. -/
def tableFailuresWith (lateFirst : Bool) (keys : List UniqueKey) (table : Table) : List TableFailure :=
  beforeRowidFailures lateFirst table ++ (if rowidsDistinct table then [] else [.rowid]) ++
  afterRowidFailures lateFirst table ++ (match failingKeys keys table with | [] => [] | failing@(_ :: _) => [.keys failing])

/-- Every failure of the table for a write that runs each CHECK constraint, as an INSERT does
({name}`tableFailuresWith` of {name}`CatalogTable.hasChecks`). -/
def tableFailures (keys : List UniqueKey) (table : Table) : List TableFailure :=
  tableFailuresWith table.shape.hasChecks keys table

/-- The first failure of the table ({name}`tableFailuresWith`), none when the table has none. -/
def firstFailureWith (lateFirst : Bool) (keys : List UniqueKey) (table : Table) : Option TableFailure :=
  (tableFailuresWith lateFirst keys table).head?

/-- The first failure of the table ({name}`tableFailures`), none when the table has none. -/
def firstFailure (keys : List UniqueKey) (table : Table) : Option TableFailure :=
  firstFailureWith table.shape.hasChecks keys table

/-- The failure of one row by itself: the first NOT NULL, {lit}`STRICT` or CHECK failure, in
SQLite's order ({name}`firstFailure` of a table of the row alone, with no key). SQLite checks
these before the keys of the row. -/
def rowFailure (shape : CatalogTable) (row : Row) : Option TableFailure :=
  firstFailure [] { shape, rows := [row] }


/-! The constraints that SQLite may name for a plain UPDATE that fails. SQLite changes the rows one
at a time, in an order that its query planner chooses, and checks each changed row against the
table at that time (SQLite 3.51, measured with the {lit}`sqlite3` shell). The model computes the
table after the UPDATE ({name}`Belay.Sqlite.Model.LiteralData.updated`) and checks it once.

For an UPDATE of one row the two agree: the table at that time is the table after the UPDATE. For
an UPDATE of several rows, the candidates are the failures that can be the first failure of each
changed row: its NOT NULL, {lit}`STRICT` or CHECK failure, a rowid of another row, or each key on
which its new values conflict with another row in its old values or in its new values, in SQLite's
order of checks. An UPDATE runs only the CHECK constraints that read a column that it changes
({name}`Belay.Sqlite.Model.CatalogTable.updateRunsChecks`), and this moves the late type check
after the rowid check when it runs none.
The argument that this list contains SQLite's choice: SQLite fails at the first changed row
{lit}`r` that fails, in the order that it visits the rows. The failures of {lit}`r` by itself do
not depend on the other rows. A rowid or a key on which {lit}`r` conflicts is that of a row
{lit}`j` of the table at that time, which is in its old values (SQLite has not changed it yet) or
in its new values. So the first failure of {lit}`r` in SQLite's order is in the list, whether
the conflicts before it happen in SQLite's order of the rows or not.
The argument does not use the form of the keys: it holds for keys with expression terms and for
partial unique indexes whose filter reads an assigned column. The list can contain constraints
that SQLite does not name in any order of the rows.

When a unique index causes a transient conflict and the final table passes its constraints,
the support check compares each new key with the old keys of the other rows and refuses the run. -/


/-- The positions of the keys on which the row at the position conflicts ({name}`keyEqual`) with
another row of one of the lists of rows. The lists are the rows of the table before and after an
UPDATE, which have the same positions ({name}`updated`). -/
def rowConflicts (keys : List UniqueKey) (states : List (List Row)) (position : Nat) (row : Row) : List Nat :=
  (List.range keys.length).filter fun index => (keys[index]?).any fun key =>
    states.any fun rows => rows.zipIdx.any fun (other, place) => place != position && keyEqual key other row

/-- Whether the row at the position has the rowid of another row of one of the lists of rows,
the rows of the table before and after an UPDATE. -/
def rowidConflicts (states : List (List Row)) (position : Nat) (row : Row) : Bool :=
  states.any fun rows => rows.zipIdx.any fun (other, place) => place != position && other.rowid == row.rowid

/-- The failures that can be the first failure of a changed row of the table after an UPDATE
({lit}`result`), in SQLite's order of checks: its first failure by itself before the rowid check
({name}`beforeRowidFailures` of the row alone), when it has one; otherwise a rowid that another row
of the table before the UPDATE ({lit}`before`) or after it has ({name}`rowidConflicts`), and then
its first failure after the rowid check ({name}`afterRowidFailures`), or else the keys on which it
conflicts with another row ({name}`rowConflicts`). A conflict depends on the rows that SQLite has
changed at that time, so the failures after a conflict are in the list too. The list is empty
when the row has none of these. {lit}`lateFirst` says whether the UPDATE runs a CHECK constraint
({name}`CatalogTable.updateRunsChecks`). -/
def changedRowFailures (lateFirst : Bool) (keys : List UniqueKey) (before result : Table) (position : Nat)
    (row : Row) : List TableFailure :=
  let alone : Table := { shape := result.shape, rows := [row] }
  match (beforeRowidFailures lateFirst alone).head? with
  | some failure => [failure]
  | none =>
    (if rowidConflicts [before.rows, result.rows] position row then [.rowid] else []) ++
    match (afterRowidFailures lateFirst alone).head? with
    | some failure => [failure]
    | none => match rowConflicts keys [before.rows, result.rows] position row with
      | [] => []
      | failing@(_ :: _) => [.keys failing]

/-- The positions of the rows of the table that the UPDATE changes ({name}`selected`). -/
def selectedPositions (context : Resolved.EvalContext) (filter : Option Resolved.Expr) (table : Table) : List Nat :=
  (table.rows.zipIdx.filter fun (row, _) => selected context filter row).map (·.2)

end LiteralData

/-- The constraints that SQLite may name for one failure of a changed row of the table at the
position: with {lit}`exact`, those of {name}`Catalog.candidates`; without it, each failing key
of the row, because the keys that SQLite meets depend on the order of the rows. -/
def Catalog.rowCandidates (catalog : Catalog) (table : Nat) (exact : Bool) : TableFailure → List ConstraintFailure
  | .keys (first :: rest) =>
    if exact then catalog.candidates table (.keys (first :: rest)) else (first :: rest).map (.key table)
  | failure@(.keys []) | failure@(.notNull _) | failure@(.strictType _ _) | failure@(.check _) | failure@.rowid =>
    catalog.candidates table failure

/-- The report of a plain UPDATE of the table at the position, from the positions of the changed
rows, the positions of the assigned columns ({lit}`assigned`), and the tables before the UPDATE
({lit}`before`) and after it ({lit}`result`): the
{name}`Catalog.rowCandidates` of the {name}`LiteralData.changedRowFailures` of each changed row,
exact when at most one row changes. With one changed row, no other row changes, so its conflicts
do not depend on an order, and the first of its failures is SQLite's. A
table whose changed rows have no failure (a table that failed before the UPDATE) gives the
candidates of each of its failures ({name}`LiteralData.tableFailuresWith`). With several changed rows
the reason is {name}`CandidateReason.rowOrder`. -/
def Catalog.updateReport (catalog : Catalog) (table : Nat) (keys : List UniqueKey) (assigned positions : List Nat)
    (before result : Table) : ConstraintReport :=
  let exact := positions.length ≤ 1
  let lateFirst := result.shape.updateRunsChecks assigned
  let rowFailures := fun position =>
    ((result.rows[position]?).map (LiteralData.changedRowFailures lateFirst keys before result position)).getD []
  let failures := match positions.flatMap fun position =>
      if exact then (rowFailures position).take 1 else rowFailures position with
    | [] => LiteralData.tableFailuresWith lateFirst keys result
    | found@(_ :: _) => found
  { candidates := failures.flatMap (catalog.rowCandidates table exact),
    reason := if exact then .primaryKeyPlace else .rowOrder }

/-! The failure of an INSERT, in the order in which SQLite meets it: the rows in VALUES order, and
for each row its checks before the next row. For an INSERT with {lit}`ON CONFLICT` clauses or
algorithms, the failure of the row at which the statement stops, along the branches of
{name}`Belay.Sqlite.Model.LiteralData.upsertRow`. Theorems tie each failure to the checks of the
write, so a write that fails a constraint has a failure. -/

namespace LiteralData

/-- The rows of an INSERT that SQLite checks for constraints: those before the first row whose
rowid alias SQLite refuses ({name}`aliasMismatch`), or all rows when there is no such row. -/
def checkedPrefix (table : Table) (values : List (List Value)) : List (List Value) :=
  match values.findIdx? (aliasMismatch table.shape) with
  | some index => values.take index
  | none => values

/-- The failure of a plain INSERT of the rows: the first failure ({name}`firstFailure`) of the
table with the first rows inserted, for the fewest rows of {name}`checkedPrefix` that fail; and
when no such count fails, the first failure of the table with all checked rows inserted. -/
def insertFailure (keys : List UniqueKey) (table : Table) (values : List (List Value)) : Option TableFailure :=
  let checked := checkedPrefix table values
  ((List.range checked.length).findSome? fun count => firstFailure keys (inserted table (checked.take (count + 1)))).orElse
    fun _ => firstFailure keys (inserted table checked)

/-- The failure of one row of an INSERT with clauses or algorithms, along the branches of
{name}`upsertRow`:

* the row by itself ({name}`rowFailure`: NOT NULL, {lit}`STRICT` and CHECK in SQLite's order). As
  {name}`upsertRow` does, this checks the late types before the conflicts of the row; SQLite checks
  them after the rowid in a table without a CHECK constraint, so for a row that fails both the
  message names the type where SQLite names the rowid;
* with a clause {lit}`DO NOTHING` that handles the row, none;
* with a clause {lit}`DO UPDATE`, the first failure of the table with the updated row, for a write
  that runs the CHECK constraints that read an assigned column
  ({name}`firstFailureWith` of {name}`CatalogTable.updateRunsChecks`);
* otherwise the keys that are not REPLACE and on which the row conflicts, when there are some;
* otherwise the first failure of the table without the rows that REPLACE deletes, with the row. -/
def upsertRowFailure (context : Resolved.EvalContext) (keys : List UniqueKey) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (table : Table) (values : List Value) : Option TableFailure :=
  let proposed := proposedRow table values
  (rowFailure table.shape proposed).orElse fun _ =>
  match handlingClause keys clauses table proposed with
  | some (clause, existing) => match clause.action with
    | .nothing => none
    | .update assignments _ =>
      let changed := movedRowid table.shape.rowidAlias
        (assignFrom context table.shape.columns assignments (existing.values ++ proposed.values) existing)
      firstFailureWith (table.shape.updateRunsChecks (assignments.map (·.1))) keys (replaceRow table existing changed)
  | none => match (List.range keys.length).filter fun index =>
        algorithmAt policy.keys index != .replace && conflictsAt keys table proposed index with
    | [] => let kept := replaced keys policy.keys table proposed
      firstFailure keys { kept with rows := kept.rows ++ [proposed] }
    | failing@(_ :: _) => some (.keys failing)

end LiteralData
end Belay.Sqlite.Model
