module

public import BelaySqliteDomain.Write.Types
public import BelaySqliteDomain.Write.ForeignKeyState

@[expose] public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- What one statement does to the database, without its position (ADR 0006): the
database after it, or the error with the database that the statement reached, which
the script decides to keep or not ({lit}`SqlState.publish`). For example, a FAIL failure
of an INSERT reaches the database with its earlier rows. -/
abbrev Effect := Except (ExecutionError × Database) Database

/-- The database of an effect: the database after it, or the database that its error
reached. -/
def effectDatabase : Effect → Database
  | .ok database => database
  | .error (_, database) => database

/-! This module records the effect, written rows and counter changes of row-by-row writes. -/

/-- What a write that runs row by row gives: its effect, the rows that it wrote
({name}`KeyState.written`), what it does to the counters of the connection, and whether the model
describes it on the database. -/
structure KeyRun where
  /-- The effect of the write. -/
  effect : Effect
  /-- The rows that the statement wrote, for its {lit}`RETURNING` rows. -/
  written : List Row
  /-- What the write does to the counters of the connection ({name}`Counts`). -/
  counts : Counts := {}
  /-- Whether the model describes the write: its rows are described ({name}`KeyStop.undescribed`
  does not occur), no subquery reads a table while an action or a trigger changes the tables,
  every table that an action or a trigger changed satisfies its constraints before the write,
  and every changed table has bounded rowids. -/
  ready : Bool
  /-- Companion images after nested writes. The local effect supplies the focused image. -/
  images : Option (Schemas Database) := none

/-! A statement run records its effect, counter changes and alternative executions. -/

/-- A further possible execution of a statement, beside the execution that the model's own
traversal takes (ADR 0019, D4, amended 2026-10-25). An index can change rowids, partial writes and
the precedence of errors, so one statement can have several admitted results. Each one is complete:
it has its own effect, its own counts for the counters of the connection and its own rows
of a write that checks foreign keys. Two executions are never merged field by field. -/
structure StatementRun.Alternative where
  /-- The effect of this execution ({lit}`StatementRun.effect`). -/
  effect : Effect
  /-- What this execution does to the counters of the connection ({lit}`StatementRun.counts`). -/
  counts : Counts := {}
  /-- The rows that this execution wrote, when it checks foreign keys ({lit}`StatementRun.keyRows`). -/
  keyRows : Option (List Row) := none
  /-- Companion images after nested writes. The local effect supplies the focused image. -/
  images : Option (Schemas Database) := none

/-- What running one statement on a database gives: its effect, whether the model
describes it on the database (the support check), what it does to the counters of its
connection, and for a write that checks foreign keys the rows that it wrote. All read the same
computation of the write or the query (ADR 0024, D2). These fields describe the execution that the
model's own traversal takes; {lit}`alternatives` lists the other admitted executions. -/
structure StatementRun where
  /-- The effect of the statement ({lit}`literalStep`). -/
  effect : Effect
  /-- Whether the model describes the statement on the database ({lit}`statementReady`). -/
  ready : Bool
  /-- What the statement does to the counters of the connection, for a success and for a failure
  ({name}`Counts`); the default leaves all three, as every statement except a write does. -/
  counts : Counts := {}
  /-- The rows that a write that checks foreign keys wrote ({name}`KeyRun.written`); none for
  every other statement. -/
  keyRows : Option (List Row) := none
  /-- The other admitted executions of the statement, each with its own effect and counts; none for
  every statement that the model describes with one next state. The support check
  ({lit}`ready`) covers the statement and all its executions. -/
  alternatives : List StatementRun.Alternative := []
  /-- Companion images after nested writes. The local effect supplies the focused image. -/
  images : Option (Schemas Database) := none

/-- The run of an alternative execution as a run of its own, for the functions that read one run
({name}`StatementRun`). Its support check is true, because {lit}`ready` of the statement's run covers every
execution. -/
def StatementRun.Alternative.toRun (alternative : StatementRun.Alternative) : StatementRun :=
  { effect := alternative.effect, ready := true, counts := alternative.counts, keyRows := alternative.keyRows,
    images := alternative.images }

/-- Whether an effect is no error with the reason {name}`ExecutionError.unmodeled`. An execution with
such an effect has no output ({lit}`Output.ofStep`), and a step that has one ends the run. -/
def Effect.isModeled : Effect → Bool
  | .ok _ => true
  | .error (reason, _) => reason != .unmodeled

/-- The effects of all admitted executions of a run: its own, then those of its alternatives. A law
about every admitted execution of a statement reads this list. -/
def StatementRun.effects (run : StatementRun) : List Effect :=
  run.effect :: run.alternatives.map (·.effect)

/-- The run of a write whose plain computation gives the effect, the support check and the
counts: the same with foreign keys off, and with them on the run of the keys
({name}`KeyRun`), described when both are. -/
def StatementRun.withKeys (effect : Effect) (ready : Bool) (counts : Counts) : Option KeyRun → StatementRun
  | none => { effect, ready, counts }
  | some run => { effect := run.effect, ready := ready && run.ready, counts := run.counts, keyRows := some run.written,
                  images := run.images }

end Belay.Sqlite.Model
