import Belay.Sqlite.Program.Monad

set_option doc.verso true

/-! Run ordinary SQL programs on different connections in one sequential program.
A handle selects a connection. A file name identifies its persistent database. -/

namespace Belay.Sqlite

export Model (SqliteSystem)

/-- One path through a program. SQL errors are statement outputs. A model restriction or
a handle error stops that path and gives an error in {lit}`value`. -/
structure SqliteRun (α : Type) where
  /-- The returned value, or the reason this path stopped. -/
  value : Except String α
  /-- All handles and files at the end of the run. -/
  system : SqliteSystem
  /-- The statements' outputs in order, each tagged with the handle that sent it. -/
  outputs : List (Int × Output)
  /-- The next clock index. Only statement calls advance it, including a call that ends the run. -/
  nextIndex : Nat

/-- A sequential program over SQLite connections. Use {lit}`do` notation to combine
{lit}`SqliteProgram.openConnection`, {lit}`SqliteProgram.onConnection` and
{lit}`SqliteProgram.close`. For one connection, {name}`Sql` suffices. -/
inductive SqliteProgram (α : Type) where
  /-- Finish with a value. -/
  | pure (value : α)
  /-- Open a handle and continue on success. -/
  | openHandle (handle : Int) (file : Option String) (rest : SqliteProgram α)
  /-- Close a handle and continue on success. -/
  | closeHandle (handle : Int) (rest : SqliteProgram α)
  /-- Send a statement and pass its output to the continuation. -/
  | exec (handle : Int) (statement : Model.Syntax.Statement) (parameters : List Value)
      (rest : Output → SqliteProgram α)

namespace SqliteProgram

/-- Sequence two programs. The second can select its next handle from the first result. -/
def bind {α β : Type} : SqliteProgram α → (α → SqliteProgram β) → SqliteProgram β
  | .pure value, next => next value
  | .openHandle h file rest, next => .openHandle h file (rest.bind next)
  | .closeHandle h rest, next => .closeHandle h (rest.bind next)
  | .exec h stmt params rest, next => .exec h stmt params fun out => (rest out).bind next

/-- Use {lit}`do` notation to sequence operations and read their results. -/
instance : Monad SqliteProgram where
  pure := SqliteProgram.pure
  bind := SqliteProgram.bind

/-- Open a private memory database by default. Give the same file key again to reopen
its committed contents, for example {lit}`openConnection 2 (some "orders")`.
Two live handles can use the same file. Calls finish in sequence, but transactions
may overlap. The model assumes a rollback journal and private caches. It excludes
WAL, shared cache, concurrent statements, cache spills and external writers. -/
def openConnection (handle : Int) (file : Option String := none) : SqliteProgram Unit :=
  .openHandle handle file (.pure ())

/-- Close a handle and discard its uncommitted changes. A private memory database
disappears on close. -/
def close (handle : Int) : SqliteProgram Unit :=
  .closeHandle handle (.pure ())

/-- Send every statement to the chosen handle, retaining the original continuations. -/
private def liftSql {α : Type} (handle : Int) : Sql α → SqliteProgram α
  | .pure value => .pure value
  | .exec stmt params rest => .exec handle stmt params fun out => liftSql handle (rest out)

/-- Run a {name}`Script` or an existing {name}`Sql` program on one handle. For example,
{lit}`onConnection 1 (sql r"SELECT 1")` returns the script's list of outputs.
An SQL error is an output, so the program can inspect it and choose what to do next. -/
def onConnection {σ α : Type} [Runnable σ α] (handle : Int) (program : σ) : SqliteProgram α :=
  liftSql handle (Runnable.toSql program)

/-- Both runners follow the same steps. The caller chooses which successors to visit,
so requesting only the first run never executes the other continuations. -/
private def evaluate {α β : Type} (finish : SqliteRun α → β)
    (choose : Model.SystemExecution → List Model.SystemExecution → (Model.SystemExecution → β) → β)
    (clock : Option Clock) (system : SqliteSystem) (index : Nat) (trace : List (Int × Output)) :
    SqliteProgram α → β
  | .pure value => finish ⟨.ok value, system, trace.reverse, index⟩
  | .openHandle h file rest =>
    match system.openConnection h file with
    | .error reason => finish ⟨.error reason, system, trace.reverse, index⟩
    | .ok next => evaluate finish choose clock next index trace rest
  | .closeHandle h rest =>
    match system.close h with
    | .error reason => finish ⟨.error reason, system, trace.reverse, index⟩
    | .ok next => evaluate finish choose clock next index trace rest
  | .exec h stmt params rest =>
    match system.runSession h runContext clock index stmt params with
    | .ended reason => finish ⟨.error reason, system, ((h, .unmodeled reason) :: trace).reverse, index + 1⟩
    | .continued output next others =>
      choose ⟨output, next⟩ others fun step =>
        evaluate finish choose clock step.next (index + 1) ((h, step.output) :: trace) (rest step.output)

/-- Run the model's first traversal. By default the program starts with no handles or files
and no clock. To resume, pass the previous run's system and next index with the same clock. -/
def run {α : Type} (program : SqliteProgram α) (system : SqliteSystem := Model.SqliteSystem.empty)
    (clock : Option Clock := none) (index : Nat := 0) : SqliteRun α :=
  evaluate id (fun first _ visit => visit first) clock system index [] program

/-- Follow every represented statement successor, with the first traversal first.
Each continuation sees its own output and system. A stopped path keeps its reason.
Use {name}`run` for one example when enumeration would be expensive. -/
def runAll {α : Type} (program : SqliteProgram α) (system : SqliteSystem := Model.SqliteSystem.empty)
    (clock : Option Clock := none) (index : Nat := 0) : List (SqliteRun α) :=
  evaluate (fun result => [result]) (fun first others visit => (first :: others).flatMap visit)
    clock system index [] program

end SqliteProgram
end Belay.Sqlite
