import Belay.Sqlite.Model
import Lean.Elab.Term
import Belay.Sqlite.Model.Codec

set_option doc.verso true

/-! The surface's scripts (ADR 0017, D3): a fixed list of statements, as in a {lit}`.sql` file,
each with the values bound to its parameters (ADR 0019, D1). Scripts form a monoid under
{lit}`++`, with {lit}`Script.empty` as its unit, and the append keeps each statement's values.
The term {lit}`sql r"..."` of {lit}`Belay/Sqlite/Program/ScriptTerms.lean` gives a script that binds no
values for a text without parameters, and otherwise {lit}`Script.withValues` of that script with
the values of the parameters. {lit}`Script.withValues` also binds values that the notation cannot
express. -/

namespace Belay.Sqlite

/-- SQL text as data: its statements in order, as the translation gives them, each with the
values bound to its parameters. For example, {lit}`sql r"COMMIT"` is the script of one
statement, {name}`Belay.Sqlite.Model.Syntax.Statement.commit`, with no values. -/
structure Script where
  /-- The statements, in the order of the text, each with the values bound to its parameters:
  item {lit}`n` (from 1) of the list is the value of parameter {lit}`n`, and a parameter without
  an item is NULL. -/
  statements : List (Belay.Sqlite.Model.Syntax.Statement × List Belay.Sqlite.Model.Value)

namespace Script

/-- The script without statements, the unit of {lit}`++`. For example,
{assert}`Script.empty.statements = []`. -/
def empty : Script := ⟨[]⟩

/-- The statements of the first script, then the statements of the second, each with its
values. -/
instance : Append Script := ⟨fun first second => ⟨first.statements ++ second.statements⟩⟩

/-- For all scripts {lit}`p` and {lit}`q`, the statements ({name}`Script.statements`) of
{lit}`p ++ q` are those of {lit}`p`, then those of {lit}`q`. For example,
{lean}`(Script.empty ++ Script.empty).statements = Script.empty.statements ++ Script.empty.statements`.
Proof sketch: the definition of {lit}`++`. -/
@[simp] theorem statements_append (p q : Script) : (p ++ q).statements = p.statements ++ q.statements := rfl

/-- For every script {lit}`p`, {name}`Script.empty` before {lit}`p` gives {lit}`p`. Proof sketch:
the lists are equal by definition. -/
@[simp] theorem empty_append (p : Script) : empty ++ p = p := rfl

/-- For every script {lit}`p`, {name}`Script.empty` after {lit}`p` gives {lit}`p`. Proof sketch:
the lists are equal ({name}`List.append_nil`). -/
@[simp] theorem append_empty (p : Script) : p ++ empty = p := by
  cases p
  show Script.mk (_ ++ []) = _
  rw [List.append_nil]

/-- For all scripts {lit}`p`, {lit}`q` and {lit}`r`, {lit}`(p ++ q) ++ r` is {lit}`p ++ (q ++ r)`,
so a chain needs no parentheses. Proof sketch: list append is associative
({name}`List.append_assoc`). -/
theorem append_assoc (p q r : Script) : p ++ q ++ r = p ++ (q ++ r) := by
  cases p; cases q; cases r
  show Script.mk (_ ++ _ ++ _) = Script.mk (_ ++ (_ ++ _))
  rw [List.append_assoc]

/-- The script with the values bound to the parameters of its statements: statement {lit}`i`
(from 0) gets item {lit}`i` of {lit}`values`, or the empty list when {lit}`values` has no such
item, in place of the values that it had ({name}`Belay.Sqlite.Model.bindValues`). For example,
{lean}`(Script.empty.withValues [[.integer 1]]).statements = []`. The term {lit}`sql "..."` of a text with
parameters is this function of the script without values, so a script that the notation does
not give, such as one with a value list computed from data, uses it directly. -/
def withValues (script : Script) (values : List (List Belay.Sqlite.Model.Value)) : Script :=
  ⟨Belay.Sqlite.Model.bindValues (script.statements.map (·.1)) values⟩

/-- For every script and list of lists of values, {name}`Script.withValues` keeps the statements
of the script and changes only their values. Proof sketch:
{name}`Belay.Sqlite.Model.map_fst_bindValues`. -/
@[simp] theorem withValues_statements (script : Script) (values : List (List Belay.Sqlite.Model.Value)) :
    (script.withValues values).statements.map (·.1) = script.statements.map (·.1) :=
  Belay.Sqlite.Model.map_fst_bindValues _ values

end Script

end Belay.Sqlite

/-! The surface's values (ADR 0017, D3): the model's {lit}`Value` with SQLite's five storage
classes, its comparison, truth and storage with their lemmas, and the coercions from Lean
literals. Each name is the model's declaration, given again under {lit}`Belay.Sqlite`, so that
{lit}`open Belay.Sqlite` finds it. -/

namespace Belay.Sqlite

export Belay.Sqlite.Model (Value Value.null Value.integer Value.real Value.text Value.blob
  Value.compare Value.compare_null Value.truth Value.truth_eq_true Value.truth_and Value.truth_or
  Value.truth_not Value.and Value.or Value.not Value.store Value.store_integer_text Value.store_store
  Value.store_null Truth Truth.true Truth.false Truth.unknown Truth.and Truth.or Truth.not Affinity)

/-- An integer literal is an INTEGER value. For example, {lean}`(10 : Value)` is
{lean}`Value.integer 10`. -/
instance (n : Nat) : OfNat Value n := ⟨.integer n⟩

/-- A string is a TEXT value with its UTF-8 bytes. For example, {lean}`(("acme" : String) : Value)`
is the TEXT {lit}`'acme'`. -/
instance : Coe String Value := ⟨fun text => .text text.toUTF8.toList⟩

/-- A Lean {lean}`Int64` is the INTEGER value of {lean}`Int64.toInt`, so a parameter {lit}`$id` of a
variable {lit}`id : Int64` binds an INTEGER. For example, {lean}`((-3 : Int64) : Value)` is
{lean}`Value.integer (-3)`. -/
instance : Coe Int64 Value := ⟨fun n => .integer n.toInt⟩

/-- A decimal literal is a REAL value with the bits of the nearest double. For example,
{lean}`(2.5 : Value)` is the REAL 2.5. -/
instance : OfScientific Value := ⟨fun mantissa negative exponent =>
  .real (OfScientific.ofScientific mantissa negative exponent : Float).toBits⟩

open Lean Elab Term

/-- The time of the text in Julian-day milliseconds, as SQLite's date functions read a time
value without modifiers ({name}`Belay.Sqlite.Model.DateTime.ofArguments`): a date, a date and a
time, a time on 2000-01-01, or a Julian day number, each in UTC. It is
{lean}`(none : Option Int)` for a text that the functions do not read as a time, for a time
after 9999-12-31 23:59:59.999 or before the first Julian day ({name}`Belay.Sqlite.Model.validJulianDay`),
and for {lit}`now`, which reads the clock. -/
def timeOfText? (text : String) : Option Int :=
  (Belay.Sqlite.Model.DateTime.ofArguments 0 [.text text.toUTF8.toList]).map
    (·.computeJulianDay.julianMilliseconds)

end Belay.Sqlite

/-! The surface's databases (ADR 0017, D3, amended 2026-10-22; ADR 0022, D5): a
{lit}`Database` holds a model database and its proof of {lit}`Database.Valid` under the pinned
profile, so a proof about it gets the facts of a valid database without a hypothesis.
{lit}`Database.Raw` is the model database without the proof. -/

namespace Belay.Sqlite

export Belay.Sqlite.Model (Profile Profile.pinned Catalog Database.Valid Database.Admitted
  ForeignKeyMapping Catalog.foreignKeyMapping Database.RowReferencesHold Database.ParentSchemasCompatible
  Database.NotNull Database.ChecksHold Database.TypesFit Database.KeysUnique
  Database.RowidsDistinct)

/-- The model database without the proof that it is valid. A claim that must also cover a
database that SQLite does not write with its statements, such as a file that another program
wrote, is stated over it, with the hypothesis {name}`Belay.Sqlite.Model.Database.Admitted`. -/
abbrev Database.Raw := Belay.Sqlite.Model.Database

/-- A database with its proof that it is valid under the pinned profile
({name}`Belay.Sqlite.Model.Profile.pinned`): every fact of an admitted database holds, and the
NOT NULL, CHECK, type and key constraints of every table hold. For example,
{lit}`Database.empty` has no tables. -/
structure Database where
  /-- The model database, without the proof. -/
  raw : Database.Raw
  /-- The proof that the model database is valid under the pinned profile. -/
  valid : raw.Valid Profile.pinned

namespace Database

/-- The database without tables. -/
def empty : Database := ⟨{}, by decide⟩

/-- For every database: in every row of every table, a NOT NULL column holds no NULL
({name}`Belay.Sqlite.Model.Database.NotNull`). A table without rows satisfies it. Proof sketch:
the field of the stored proof of validity. -/
theorem notNull (db : Database) : db.raw.NotNull := db.valid.notNull

/-- For every database: every row of every table satisfies every CHECK constraint of its
table, which means that the condition is not false on the row: a condition that is NULL passes
({name}`Belay.Sqlite.Model.Database.ChecksHold`). A table without CHECK constraints or without
rows satisfies it. Proof sketch: the field of the stored proof of validity. -/
theorem check (db : Database) : db.raw.ChecksHold := db.valid.check

/-- For every database: no two rows of a table conflict on its PRIMARY KEY, a UNIQUE
constraint or a unique index ({name}`Belay.Sqlite.Model.Database.KeysUnique`). Two rows with a
NULL in the key do not conflict, nor do two rows of a partial index whose filter is false or
NULL for one of them. A table without keys or with at most one row satisfies it. Proof sketch: the field
of the stored proof of validity. -/
theorem unique (db : Database) : db.raw.KeysUnique := db.valid.unique

/-- For every database: no two rows of a table share a rowid
({name}`Belay.Sqlite.Model.Database.RowidsDistinct`). Proof sketch: a valid database is
admitted, and an admitted database has distinct rowids
({name}`Belay.Sqlite.Model.Database.Valid.rowid_unique`). -/
theorem rowid_unique (db : Database) : db.raw.RowidsDistinct := db.valid.rowid_unique

/-- The catalog of the database: its tables, columns, keys, constraints, indexes and triggers. -/
def catalog (db : Database) : Catalog := db.raw.catalog

/-- The rows of the named table, each as its values in column order, or
{lean}`(none : Option (List (List Value)))` when the database has no table of that name. The
name is matched as SQLite matches names, with ASCII case ignored. -/
def rows (db : Database) (name : String) : Option (List (List Value)) :=
  (db.raw.catalog.findTable (Belay.Sqlite.Model.Identifier.ofString name)).map fun (position, _) =>
    (db.raw.rows.getD position []).map (·.values)

/-- The database has the catalog of the schema database: the catalogs of the two databases are
equal, so they have the same tables, columns, keys, constraints, indexes, views and triggers.
The rows of either database can be any rows. For example, {lit}`db.HasCatalog schema` with a
schema {lit}`schema := db! "CREATE TABLE t(a NOT NULL)"` holds for every database with that one
table and any valid rows. Use it as the premise of a claim about every database of a schema. -/
def HasCatalog (db schema : Database) : Prop := db.raw.catalog = schema.raw.catalog

/-- {name}`HasCatalog` is decided by the comparison of the two catalogs. -/
instance (db schema : Database) : Decidable (db.HasCatalog schema) :=
  inferInstanceAs (Decidable (db.raw.catalog = schema.raw.catalog))

end Database

/-- Two databases are equal exactly when their model databases are equal, because the proof of validity
is a proposition. The decision compares the catalog and all rows. Use it to decide a claim that fixes
the database, for example {lit}`db = sample`. -/
instance : DecidableEq Database := fun first second =>
  if same : first.raw = second.raw then isTrue (by cases first; cases second; cases same; rfl)
  else isFalse fun equal => same (congrArg Database.raw equal)

end Belay.Sqlite

/-! The execution environment of a run (ADR 0017, D3, its clock amendment): the inputs of a run
other than the database. It holds the clock and the counters of the connection; the runs use the
pinned profile. A statement that reads the clock, such as {lit}`CURRENT_TIMESTAMP` or
{lit}`date('now')`, runs with the clock's time, and ends the run when the environment has no clock.
{lit}`clockAt "2026-10-20 12:00:00"` gives that time to every statement, and the text is
checked where it is written. A statement that calls {lit}`changes()`, {lit}`total_changes()` or
{lit}`last_insert_rowid()` reads the counter from the connection, and ends the run when the
environment does not know that counter; {lit}`Env.newConnection` knows all three (ADR 0024). -/

namespace Belay.Sqlite

open Lean Elab Term

export Belay.Sqlite.Model (Clock clockUnmodeled Counters Counters.newConnection CounterKind counterUnknownReason)

/-- The inputs of a run other than the database. For example, {lit}`Env.default` has no clock and
knows no counter, {lit}`clockAt "2026-10-20 12:00:00"` gives that time to every statement, and
{lit}`Env.newConnection` is the environment of a new connection. Use {lit}`Env.default` when no
statement reads the clock or a counter that the script does not set first. -/
structure Env where
  /-- The clock: for each statement of a run, by its zero-based index, the time in Julian-day
  milliseconds, as SQLite's {lit}`xCurrentTimeInt64` gives it. Without a clock, a statement that
  reads the clock gives {name}`Belay.Sqlite.Model.Output.unmodeled` with the reason {name}`clockUnmodeled`, and the
  run ends at it. -/
  clock : Option Clock := none
  /-- The counters of the connection at the start of the run (ADR 0024). Each counter that the
  environment does not know is unknown: a statement that calls the function of an unknown counter
  gives {name}`Belay.Sqlite.Model.Output.unmodeled` with the reason
  {name}`Belay.Sqlite.Model.counterUnknownReason`, and the run ends at it. A write of the run sets
  the counters that it changes, so {lit}`INSERT INTO t VALUES (1); SELECT last_insert_rowid()`
  gives the rowid of the row also from unknown counters. -/
  counters : Counters := {}

/-- The environment of a run when the run does not name one: no clock. -/
def Env.default : Env := {}

/-- The environment of a new connection: each counter is 0, as in SQLite
({name}`Belay.Sqlite.Model.Counters.newConnection`), and there is no clock. For example,
{lit}`SELECT changes()` gives 0 in it. Add a clock with {lit}`{ Env.newConnection with clock := ... }`
or {lit}`{ clockAt "2026-10-20 12:00:00" with counters := Counters.newConnection }`. -/
def Env.newConnection : Env := { counters := Counters.newConnection }

/-- The environment whose clock gives the time, in Julian-day milliseconds, to every statement.
For example, {lean}`Env.atTime 212602449600000` is 2025-01-01 00:00:00. {lit}`clockAt` gives it
from a text. -/
def Env.atTime (julianMilliseconds : Int) : Env := { clock := some fun _ => julianMilliseconds }

/-- {lit}`clockAt "TIME"`: the environment whose clock gives the time of the text to every
statement ({name}`Env.atTime` of {name}`timeOfText?`). For example,
{lit}`clockAt "2026-10-20 12:00:00"`. A text that SQLite's date functions do not read as a time
is an error at the text. -/
syntax:max (name := clockAtTerm) "clockAt " str : term

/-- The message of a text that is not a time. -/
def notATimeMessage (text : String) : String :=
  s!"SQLite's date functions do not read the text {repr text} as a time; write a date and a time in UTC, such as \"2026-10-20 12:00:00\""

/-- Elaborate {lit}`clockAt "TIME"` to {name}`Env.atTime` of the time of the text, which the
elaborator computes ({name}`timeOfText?`), or give {name}`notATimeMessage` at the text. -/
@[term_elab clockAtTerm]
def elabClockAt : TermElab := fun term _ => do
  let literal := term[1]
  let some text := literal.isStrLit? | throwUnsupportedSyntax
  match timeOfText? text with
  | some time => return mkApp (mkConst ``Env.atTime) (toExpr time)
  | none => throwErrorAt literal (notATimeMessage text)

/-- The context in which the surface resolves the statements of a run: the pinned profile
({name}`Profile.pinned`), with statements that run. -/
def runContext : Belay.Sqlite.Model.ResolveContext := { profile := Profile.pinned, mode := .execution }

end Belay.Sqlite

/-! The surface's runs of scripts on a connection (ADR 0017, D3, amended 2026-10-22; ADR 0022, D5,
amended): {lit}`Database.Raw.run` runs the statements of a script one at a time, as an
application sends them, with the model's run that resolves each statement when it runs and
continues after an error. {lit}`ProgramRun.lean`
runs programs and scripts on a {lit}`Database` and supplies its validity proof, and {lit}`RunLaws.lean` states
how runs compose. -/

namespace Belay.Sqlite

export Belay.Sqlite.Model (Output Output.rows Output.done Output.error Output.oneOf Output.unmodeled
  Output.bag Output.ranked Output.ordered orderedResult sampleRows
  Output.endsRun Output.isError Connection ScriptRun ScriptRun.ended ScriptRun.andThen)

/-- The model's run of the script on the connection, each statement with its values
({name}`Belay.Sqlite.Model.runScriptFrom`), from the first statement and without a clock.
A statement that reads the clock ends the run. -/
def Script.runOn (connection : Connection) (script : Script) : ScriptRun :=
  Belay.Sqlite.Model.runScriptFrom runContext none 0 connection script.statements

/-- The idle connection to the plain database: no open transaction, foreign keys off, as a new
SQLite connection, and the clock assignment of 0 at every position, which the run carries
without a change. Its counters are the given ones, and unknown when none are given: a statement
that calls {lit}`changes()`, {lit}`total_changes()` or {lit}`last_insert_rowid()` ends the run
at a counter that is unknown (ADR 0024). -/
def Database.Raw.connection (raw : Database.Raw) (counters : Belay.Sqlite.Model.Counters := {}) : Connection :=
  { state := { database := raw, counters } }

/-- Run the script on the plain database ({name}`Script.runOn` of
{name}`Database.Raw.connection`): the model's result that the run reached. The input and
result are plain databases, so this operation needs no validity proof. -/
def Database.Raw.run (raw : Database.Raw) (script : Script) : ScriptRun := script.runOn raw.connection

export Model (SchemaConnection SchemaRun)

/-- Start an idle connection with separate MAIN and TEMP images. Both
arguments carry their own validity proofs. The counters default to those
of a new connection. For example, {lean}`Database.empty.withTemp Database.empty`
has no tables in either schema. -/
def Database.withTemp (main temp : Database) (counters : Counters := Counters.newConnection) :
    SchemaConnection :=
  { state := { database := Model.Schemas.pair main.raw temp.raw, counters } }

/-- Execute a script on a schema connection. Continue with the connection
of the result to preserve TEMP, open transactions and counters. For example,
after creating a TEMP table the next script may refer to it by name. -/
def Script.runSession (script : Script) (connection : SchemaConnection)
    (clock : Option Clock := none) : SchemaRun :=
  Model.runSchemaScript runContext clock 0 connection script.statements

/-- Observe one SELECT including nested queries, for example
{lit}`SELECT m.x, t.x FROM main.items m, temp.items t`. An unqualified
name searches TEMP first. Supplying an initial database enables
{lit}`before.t` for this observation only. The optional clock gives the time at index zero. -/
def Script.observeSchemas (script : Script) (connection : SchemaConnection)
    (clock : Option Clock := none) (initial : Option Database := none) : Output :=
  match script.statements with
  | [(statement, parameters)] =>
    match statement.asQuery? with
    | some (query, nested) => Model.SchemaConnection.observe connection runContext query parameters clock 0 nested (initial.map (·.raw))
    | _ => .unmodeled "A schema observation requires a SELECT"
  | _ => .unmodeled "A schema observation requires exactly one statement"

end Belay.Sqlite
