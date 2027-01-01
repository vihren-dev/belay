module

public section

set_option doc.verso true

/-! The execution profile that name resolution reads: the SQLite release, its
build, the effective connection limits, the double-quoted-string settings and whether foreign
keys are on.
SQLite checks most limits while it prepares a statement, so resolution needs them;
the remaining recorded settings belong to the execution semantics. -/

namespace Belay.Sqlite.Model

/-- The effective run-time limits of a connection, as {lit}`sqlite3_limit(db, id, -1)`
reports them. A compile-time option sets the highest value and the connection can
lower it, so a profile records the value that applies. Use the documented
defaults below when no measured value exists. -/
structure Limits where
  /-- {lit}`SQLITE_LIMIT_COLUMN`: columns in a table, an index or a result list. -/
  columns : Nat
  /-- {lit}`SQLITE_LIMIT_EXPR_DEPTH`: the depth of an expression tree. -/
  expressionDepth : Nat
  /-- {lit}`SQLITE_LIMIT_COMPOUND_SELECT`: terms in a compound SELECT. -/
  compoundSelect : Nat
  /-- {lit}`SQLITE_LIMIT_FUNCTION_ARG`: arguments of one function call. -/
  functionArguments : Nat
  /-- {lit}`SQLITE_LIMIT_VARIABLE_NUMBER`: the highest parameter number. -/
  variableNumber : Nat
  /-- {lit}`SQLITE_LIMIT_LENGTH`: the bytes of one text or blob value. -/
  length : Nat
  /-- {lit}`SQLITE_LIMIT_TRIGGER_DEPTH`: nested trigger depth. -/
  triggerDepth : Nat
  deriving Repr, DecidableEq

/-- The compile-time defaults that SQLite documents for the {lit}`SQLITE_MAX_*`
options ({lit}`limits.html`), which a connection keeps when nothing lowers them:
2,000 columns, expression depth 1,000, 500 compound terms, 1,000 function
arguments, parameter number 32,766, 1,000,000,000 bytes and trigger depth 1,000. -/
def Limits.documentedDefaults : Limits where
  columns := 2000
  expressionDepth := 1000
  compoundSelect := 500
  functionArguments := 1000
  variableNumber := 32766
  length := 1000000000
  triggerDepth := 1000

/-- The parts of an execution profile that name resolution reads. Supply the
release and source id of the measured build; omit {lit}`foreignKeys` and
{lit}`recursiveTriggers` for a profile with the setting off. When no measured profile exists,
build one from the documented defaults of the release, as below. -/
structure Profile where
  /-- The release, as {lit}`sqlite_version()` reports it, for example {lit}`3.51.0`. -/
  release : String
  /-- The build, as {lit}`sqlite_source_id()` reports it. -/
  sourceId : String
  /-- The effective limits of the connection. -/
  limits : Limits
  /-- {lit}`SQLITE_DBCONFIG_DQS_DML`: whether a double-quoted name that matches no
  column is a string literal in DML statements. -/
  dqsDml : Bool
  /-- {lit}`SQLITE_DBCONFIG_DQS_DDL`: the same setting for DDL statements. -/
  dqsDdl : Bool
  /-- Whether foreign keys are on at the start of the script ({lit}`PRAGMA foreign_keys`);
  {lean}`false`, SQLite's default, when the profile does not turn them on (ADR 0018, D4). -/
  foreignKeys : Bool := false
  /-- Whether recursive triggers are on at the start of the script
  ({lit}`PRAGMA recursive_triggers`); {lean}`false`, SQLite's default, when the profile does not
  turn them on (ADR 0019, D2). -/
  recursiveTriggers : Bool := false
  deriving Repr, DecidableEq

/-- A profile with the documented default limits and the default double-quoted
string settings (both on), for the given release and source id. Use it until a
measured profile exists, as {lit}`verify` does for a release version. -/
def Profile.documented (release sourceId : String) : Profile where
  release := release
  sourceId := sourceId
  limits := Limits.documentedDefaults
  dqsDml := true
  dqsDdl := true

/-- The profile of SQLite 3.51.0, with its source id, its documented default limits and both
double-quoted string settings on ({name}`Profile.documented`), and foreign keys off at the start.
For example, {assert}`Profile.pinned.release = "3.51.0"`. -/
def Profile.pinned : Profile :=
  Profile.documented "3.51.0" "2025-11-04 19:38:17 fb2c931ae597f8d00a37574ff67aeed3eced4e5547f9120744ae4bfa8e74527b"

/-! The three counters of a SQLite connection that {lit}`changes()`, {lit}`total_changes()` and
{lit}`last_insert_rowid()` read (ADR 0024, D1 to D3): what a connection holds between two
statements ({lit}`Counters`), and what one statement does to them
({lit}`Counts`). A counter can be unknown, for a connection that the model
did not see start. -/

/-- The counters of a connection: SQLite's {lit}`db->nChange`, {lit}`db->nTotalChange` and
{lit}`db->lastRowid`. Each is known or unknown. For example,
{lit}`Counters.newConnection` is a connection that has run no statement, and
{lean}`({} : Counters)` knows none of the three. Use the default, with no counter known, when
the run does not start on a new connection. -/
structure Counters where
  /-- The value of {lit}`changes()`: the rows that the last write changed. -/
  changes : Option Nat := none
  /-- The value of {lit}`total_changes()`: the rows that all writes of the connection changed,
  with the rows of trigger programs and foreign-key actions. -/
  totalChanges : Option Nat := none
  /-- The value of {lit}`last_insert_rowid()`: the rowid of the last row inserted into a table
  with a rowid. -/
  lastInsertRowid : Option Int := none
  deriving DecidableEq, Repr

/-- The counters of a connection that has run no statement: SQLite starts each at 0. -/
def Counters.newConnection : Counters := { changes := some 0, totalChanges := some 0, lastInsertRowid := some 0 }

/-- What one statement does to the counters of its connection. For example, an INSERT of two
rows into a table with rowids gives
{lean}`({ changes := some 2, total := 2, lastRowid := some 5 } : Counts)` when the last row has
rowid 5. The default, with nothing set, is a statement that leaves all three counters. -/
structure Counts where
  /-- The value of {lit}`changes()` after the statement; none when the statement leaves it. -/
  changes : Option Nat := none
  /-- The rows that the statement adds to {lit}`total_changes()`: its own rows and the rows of
  its completed trigger programs and foreign-key actions. -/
  total : Nat := 0
  /-- The value of {lit}`last_insert_rowid()` after the statement; none when the statement
  leaves it. -/
  lastRowid : Option Int := none
  deriving DecidableEq, Repr

/-- The counters after a statement with the counts: {lit}`changes` and the last rowid take the
statement's value when it has one; the total adds the statement's rows, and stays unknown when it
was unknown. -/
def Counters.apply (counters : Counters) (counts : Counts) : Counters :=
  { changes := counts.changes.or counters.changes,
    totalChanges := counters.totalChanges.map (· + counts.total),
    lastInsertRowid := counts.lastRowid.or counters.lastInsertRowid }

/-- The counter that a call of {lit}`changes()`, {lit}`total_changes()` or
{lit}`last_insert_rowid()` reads (ADR 0024, D2). -/
inductive CounterKind where
  /-- {lit}`changes()`. -/
  | changes
  /-- {lit}`total_changes()`. -/
  | totalChanges
  /-- {lit}`last_insert_rowid()`. -/
  | lastInsertRowid
  deriving DecidableEq, Repr

/-- The value of a counter, if the connection knows it. For example, the value of
{lit}`changes()` on {lit}`Counters.newConnection` is 0. -/
def Counters.read (counters : Counters) : CounterKind → Option Int
  | .changes => counters.changes.map Int.ofNat
  | .totalChanges => counters.totalChanges.map Int.ofNat
  | .lastInsertRowid => counters.lastInsertRowid

/-- The counters that a statement reads and that the connection does not know: the first of the
kinds that the statement reads with no value. Use it before the run of the statement: a
statement with an unknown read is not described. -/
def Counters.firstUnknown (counters : Counters) (reads : List CounterKind) : Option CounterKind :=
  reads.find? (counters.read · = none)

/-- The counters as a statement that reads the kinds sees them: the value of each kind that it
reads, and unknown for every other kind. Two connections with the same view for the kinds that a
statement reads run the statement in the same way. For example, a statement that reads only
{lit}`changes()` sees none of the other two counters. -/
def Counters.view (counters : Counters) (reads : List CounterKind) : Counters where
  changes := if reads.contains .changes then counters.changes else none
  totalChanges := if reads.contains .totalChanges then counters.totalChanges else none
  lastInsertRowid := if reads.contains .lastInsertRowid then counters.lastInsertRowid else none

/-- The first counters know at most what the second know: each counter that the first knows has
the same value in the second. For example, the unknown counters are below every counters. -/
def Counters.LessKnown (first second : Counters) : Prop :=
  (first.changes = none ∨ first.changes = second.changes) ∧
  (first.totalChanges = none ∨ first.totalChanges = second.totalChanges) ∧
  (first.lastInsertRowid = none ∨ first.lastInsertRowid = second.lastInsertRowid)

end Belay.Sqlite.Model
