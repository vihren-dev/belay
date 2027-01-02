module

public import BelaySqliteDomain.Write.Types -- shake: keep
public import BelaySqliteDomain.Write.LiteralDomain
public import BelaySqliteDomain.Write.RowMutation

@[expose] public section

set_option doc.verso true

/-! The {lit}`ON CONFLICT` clauses of INSERT (ADR 0012, amendment 4, slice 5c), checked
on native SQLite 3.51.0: the proposed row, the first clause whose target key has a
conflicting row ({lit}`handlingClause`), and {lit}`DO UPDATE` of that row, which is
checked with ABORT whatever the conflict algorithms say. {lit}`UpsertRun` processes the
rows with the clauses and the conflict algorithms of slice 5d. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- The row that INSERT proposes for the cells: the rowid of {name}`newRowid` and the
cells of {name}`newCells`, which {name}`insertRow` appends. It is also the row that
{lit}`excluded` reads, so a NULL alias reads the new rowid. -/
def proposedRow (table : Table) (values : List Value) : Row :=
  { rowid := newRowid table values, values := newCells table values (newRowid table values) }

/-- The first row of the table that conflicts with the proposed row on one of the keys
({name}`keyEqual`), or none. -/
def conflictingRow (keys : List UniqueKey) (table : Table) (proposed : Row) : Option Row :=
  table.rows.find? fun row => keys.any fun key => keyEqual key row proposed

/-- The keys that a clause checks: the key of the table whose columns are its target's,
or every key for a clause without target. -/
def clauseKeys (keys : List UniqueKey) (clause : Resolved.ConflictClause) : List UniqueKey :=
  match clause.target with
  | some key => (keys.find? (·.columns? == some key)).toList
  | none => keys

/-- The first clause, in written order, whose keys ({name}`clauseKeys`) have a row that
conflicts with the proposed row, with that row; none when no clause has one. -/
def handlingClause (keys : List UniqueKey) (clauses : List Resolved.ConflictClause) (table : Table)
    (proposed : Row) : Option (Resolved.ConflictClause × Row) :=
  clauses.findSome? fun clause => (conflictingRow (clauseKeys keys clause) table proposed).map (clause, ·)

/-- The table with each row of the old row's rowid replaced by the new row. Rowids are
distinct in a valid table, so one row changes; the order of rows stays. -/
def replaceRow (table : Table) (old new : Row) : Table :=
  { table with rows := table.rows.map fun row => if row.rowid == old.rowid then new else row }

/-- Whether an updated row has a rowid alias cell that SQLite refuses with
{lit}`datatype mismatch`: the table has an alias and the row has no integer there. -/
def aliasCellMismatch (alias : Option Nat) (row : Row) : Bool :=
  match alias with
  | none => false
  | some position => match row.values[position]? with
    | some (.integer _) => false
    | some .null | some (.real _) | some (.text _) | some (.blob _) | none => true

/-- The table after a write of one row, with the row that {lit}`RETURNING` reads, when
the table passes {name}`constraints` and {name}`rowidsDistinct`; otherwise the unique or
NOT NULL failure. -/
def checkedRow (keys : List UniqueKey) (next : Table) (written : Row) :
    Except ExecutionError (Table × Option Row) :=
  if constraints keys next && rowidsDistinct next then .ok (next, some written) else .error .constraintViolation

/-- The {lit}`DO UPDATE` of an existing row: the assignments and the filter read the
existing row followed by the proposed row. A filter that is not true skips the row; the
new row takes the rowid of {name}`movedRowid`, and a non-integer alias is
{lit}`datatype mismatch`; the result is checked by {name}`checkedRow`. -/
def updateExisting (context : Resolved.EvalContext) (keys : List UniqueKey) (table : Table) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) (existing proposed : Row) : Except ExecutionError (Table × Option Row) :=
  let cells := existing.values ++ proposed.values
  if !(filter.all fun condition => Resolved.truthy (condition.eval context cells)) then .ok (table, none) else
  let changed := movedRowid table.shape.rowidAlias (assignFrom context table.shape.columns assignments cells existing)
  if aliasCellMismatch table.shape.rowidAlias changed then .error .datatypeMismatch
  else checkedRow keys (replaceRow table existing changed) changed


/-! The rows of an INSERT with {lit}`ON CONFLICT` clauses or conflict algorithms (ADR 0012,
amendment 4, slices 5c and 5d), checked on native SQLite 3.51.0. The rows are processed
one at a time, in order, so a later row sees the rows that earlier ones wrote. For each
row:

* a rowid alias that is no integer is {lit}`datatype mismatch`, which is ABORT under
  every algorithm;
* a NULL in a NOT NULL column fails with the algorithm of that column, before any
  conflict handling;
* then a cell whose storage class its {lit}`STRICT` column refuses is ABORT under every
  algorithm, as SQLite's type check is (ADR 0014, D6; checked natively with 3.51.0);
* then a CHECK constraint that the row fails fails with the statement's algorithm, else
  ABORT, and REPLACE acts as ABORT (ADR 0014, D2);
* the first clause whose target key has a conflicting row handles the row;
* otherwise a conflict on a key whose algorithm is not REPLACE fails with that
  algorithm; then every row that conflicts on a REPLACE key is deleted, and the row is
  inserted.

A failure with IGNORE skips the row; FAIL and ROLLBACK have their own errors
({lit}`ExecutionError.constraintFail`, {lit}`ExecutionError.constraintRollback`); every
other failure is ABORT. -/


/-- The algorithm at a position of a policy list, ABORT for a position without an
entry. -/
def algorithmAt (algorithms : List ConflictAlgorithm) (position : Nat) : ConflictAlgorithm :=
  algorithms.getD position .abort

/-- The error of a constraint failure with an algorithm: FAIL and ROLLBACK have their
own errors, and every other algorithm fails as ABORT. -/
def failureError : ConflictAlgorithm → ExecutionError
  | .fail => .constraintFail
  | .rollback => .constraintRollback
  | .abort | .ignore | .replace => .constraintViolation

/-- A failed constraint of a row with its algorithm: IGNORE skips the row and keeps the
table; every other algorithm is the error of {name}`failureError`. A NULL in a NOT NULL
column with REPLACE is ABORT, as the model admits no default that REPLACE could use. -/
def failedConstraint (table : Table) : ConflictAlgorithm → Except ExecutionError (Table × Option Row)
  | .ignore => .ok (table, none)
  | .rollback => .error (failureError .rollback)
  | .abort => .error (failureError .abort)
  | .fail => .error (failureError .fail)
  | .replace => .error (failureError .replace)

/-- The first column position, in table order, with NOT NULL and a NULL cell; none
when every NOT NULL cell is set. -/
def nullColumn (columns : List CatalogColumn) (values : List Value) : Option Nat :=
  (columns.zip values).findIdx? fun (column, value) => column.notNull && value == .null

/-- Whether the proposed row conflicts with a row of the table on the key at the
position. -/
def conflictsAt (keys : List UniqueKey) (table : Table) (proposed : Row) (index : Nat) : Bool :=
  (keys[index]?).any fun key => table.rows.any fun row => keyEqual key row proposed

/-- The first key position, in order, whose algorithm is not REPLACE and on which the
proposed row conflicts; SQLite checks the REPLACE keys after the others. -/
def blockingKey (keys : List UniqueKey) (algorithms : List ConflictAlgorithm) (table : Table)
    (proposed : Row) : Option Nat :=
  (List.range keys.length).find? fun index =>
    algorithmAt algorithms index != .replace && conflictsAt keys table proposed index

/-- The table without the rows that conflict with the proposed row on a key whose
algorithm is REPLACE. -/
def replaced (keys : List UniqueKey) (algorithms : List ConflictAlgorithm) (table : Table) (proposed : Row) :
    Table :=
  { table with rows := table.rows.filter fun row => !((List.range keys.length).any fun index =>
      algorithmAt algorithms index == .replace && (keys[index]?).any fun key => keyEqual key row proposed) }

/-- Insert the proposed row without a handling clause: a conflict on a key that is not
REPLACE fails with its algorithm ({name}`failedConstraint`); otherwise the rows that
conflict on REPLACE keys are deleted ({name}`replaced`), the row is appended with the
rowid that it had before the deletion, and {name}`checkedRow` checks the table. -/
def insertChecked (keys : List UniqueKey) (algorithms : List ConflictAlgorithm) (table : Table) (proposed : Row) :
    Except ExecutionError (Table × Option Row) :=
  match blockingKey keys algorithms table proposed with
  | some index => failedConstraint table (algorithmAt algorithms index)
  | none =>
    let kept := replaced keys algorithms table proposed
    checkedRow keys { kept with rows := kept.rows ++ [proposed] } proposed

/-- One row of an INSERT with clauses or algorithms: the table after it and the row that
it inserted or updated, none for a skipped row; or the error of the statement. -/
def upsertRow (context : Resolved.EvalContext) (keys : List UniqueKey) (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause)
    (table : Table) (values : List Value) : Except ExecutionError (Table × Option Row) :=
  if aliasMismatch table.shape values then .error .datatypeMismatch else
  let proposed := proposedRow table values
  match nullColumn table.shape.columns proposed.values with
  | some column => failedConstraint table (algorithmAt policy.notNull column)
  | none => if !typesFit table.shape proposed then failedConstraint table .abort else
    if !checksHold table.shape proposed then failedConstraint table policy.check else
    match handlingClause keys clauses table proposed with
    | none => insertChecked keys policy.keys table proposed
    | some (clause, existing) => match clause.action with
      | .nothing => .ok (table, none)
      | .update assignments filter => updateExisting context keys table assignments filter existing proposed

/-- One reached row of an INSERT with clauses or algorithms: the table before the row, the
row's values, and the result of {name}`upsertRow` for it. -/
structure UpsertStep where
  /-- The table before the row. -/
  before : Table
  /-- The values of the row. -/
  values : List Value
  /-- The table after the row and the row that it wrote, or the statement's error. -/
  result : Except ExecutionError (Table × Option Row)

/-- The reached rows of an INSERT with clauses or algorithms, in order: each row with the
table before it and its {name}`upsertRow` result, up to and with the first row that
fails. -/
def upsertSteps (context : Resolved.EvalContext) (keys : List UniqueKey) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (table : Table) : List (List Value) → List UpsertStep
  | [] => []
  | values :: rest =>
    let result := upsertRow context keys policy clauses table values
    { before := table, values, result } :: match result with
      | .error _ => []
      | .ok (next, _) => upsertSteps context keys policy clauses next rest

/-- The result of the reached rows ({name}`upsertSteps`) over the table: the final table
and the inserted and updated rows in row order; or the first error with the table before
its row and the rows written before it, which a FAIL failure keeps. -/
def upsertSummary (table : Table) : List UpsertStep → Except (ExecutionError × Table × List Row) (Table × List Row)
  | [] => .ok (table, [])
  | step :: rest => match step.result with
    | .error reason => .error (reason, step.before, [])
    | .ok (next, written) => match upsertSummary next rest with
      | .error (reason, reached, later) => .error (reason, reached, written.toList ++ later)
      | .ok (final, later) => .ok (final, written.toList ++ later)

/-- The rows in order ({name}`upsertRow`): the {name}`upsertSummary` of the reached rows
({name}`upsertSteps`). -/
def upsertRun (context : Resolved.EvalContext) (keys : List UniqueKey) (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause)
    (table : Table) (rows : List (List Value)) : Except (ExecutionError × Table × List Row) (Table × List Row) :=
  upsertSummary table (upsertSteps context keys policy clauses table rows)

/-- Whether every reached row ({name}`UpsertStep`) has a bounded proposed rowid, and every
table after a row has bounded rowids. SQLite chooses a random rowid after the largest one,
which the model does not describe. -/
def upsertBounded (steps : List UpsertStep) : Bool :=
  steps.all fun step => boundedInteger (newRowid step.before step.values) && match step.result with
    | .error _ => true
    | .ok (next, _) => next.rows.all (fun row => boundedInteger row.rowid)

/-- Require {name}`tableReady` before the write, {name}`aliasReady`, one stored value per
column in each row, a column at every position that a {lit}`DO UPDATE` assigns, and
{name}`upsertBounded` of the reached rows. This check does not establish the constraints of the result,
which {name}`checkedRow` checks. -/
def upsertReady (keys : List UniqueKey) (table : Table) (clauses : List Resolved.ConflictClause)
    (rows : List (List Value)) (steps : List UpsertStep) : Bool :=
  tableReady keys table && aliasReady table.shape &&
  rows.all (fun values => values.length == table.shape.columns.length &&
    (table.shape.columns.zip values).all (fun (column, value) => storedForm column.affinity value)) &&
  clauses.all (fun clause => match clause.action with
    | .nothing => true
    | .update assignments _ => assignments.all fun (position, _) => (table.shape.columns[position]?).isSome) &&
  upsertBounded steps

end LiteralData
end Belay.Sqlite.Model
