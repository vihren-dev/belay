import Belay.Sqlite.Program.Session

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
  /-- Concrete replies in order. A stopped statement has no reply. -/
  replies : List (Int × Reply)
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
  /-- Send a statement and pass one concrete reply to the continuation. -/
  | exec (handle : Int) (statement : Model.Syntax.Statement) (parameters : List Value)
      (rest : Reply → SqliteProgram α)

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
{lit}`onConnection 1 (sql r"SELECT 1")` returns the script's list of replies.
An SQL error is a reply, so the program can inspect it and choose what to do next. -/
def onConnection {σ α : Type} [Runnable σ α] (handle : Int) (program : σ) : SqliteProgram α :=
  liftSql handle (Runnable.toSql program)

/-- The extra results of a predicate descriptor on this handle. Direct
calls use the session after preparation and the live plan of that call,
as in {name}`Model.SqliteSystem.runSession`. -/
def handlePermits (system : SqliteSystem) (handle : Int) (clock : Option Clock) (index : Nat)
    (statement : Model.Syntax.Statement) (parameters : List Value) :
    Model.Bags.Ranked (List Value) → Prop :=
  match system.handles.lookup handle with
  | none => fun _ => False
  | some h =>
    match h.compile (system.locks handle h) runContext .v2 statement with
    | .ok (.ready next prepared) =>
      planPermits (prepared.livePlan next) next.session clock index parameters
    | _ => fun _ => False

/-- Select an execution and a concrete reply together. Passing the meaning as a
predicate keeps compilation and resolution for proofs out of the sample runners. -/
private abbrev Choose (β : Type) :=
  Model.SystemExecution → List Model.SystemExecution → (Model.Bags.Ranked (List Value) → Prop) →
    (Model.SystemExecution → Option Reply → β) → β

/-- All runners follow the same steps. The caller chooses which successors to visit,
so requesting only the first run never executes the other continuations. -/
private def evaluate {α β : Type} (finish : SqliteRun α → β) (choose : Choose β)
    (clock : Option Clock) (system : SqliteSystem) (index : Nat) (trace : List (Int × Output))
    (replies : List (Int × Reply)) : SqliteProgram α → β
  | .pure value => finish ⟨.ok value, system, trace.reverse, replies.reverse, index⟩
  | .openHandle h file rest =>
    match system.openConnection h file with
    | .error reason => finish ⟨.error reason, system, trace.reverse, replies.reverse, index⟩
    | .ok next => evaluate finish choose clock next index trace replies rest
  | .closeHandle h rest =>
    match system.close h with
    | .error reason => finish ⟨.error reason, system, trace.reverse, replies.reverse, index⟩
    | .ok next => evaluate finish choose clock next index trace replies rest
  | .exec h stmt params rest =>
    let (complete, covered) := system.sessionCoverage h runContext clock index stmt params
    let (first, others) := match complete with
      | .ended reason => (Model.SystemExecution.mk (.unmodeled reason) system, covered)
      | .continued output next rest => (⟨output, next⟩, rest)
    choose first others (handlePermits system h clock index stmt params) fun step selected =>
      let trace := (h, step.output) :: trace
      match selected with
      | none =>
        let reason := match step.output with
          | .unmodeled reason => reason
          | .rows .. | .error .. | .done .. | .oneOf .. | .permitted .. => Model.unmodeledHere
        finish ⟨.error reason, step.next, trace.reverse, replies.reverse, index + 1⟩
      | some reply =>
        evaluate finish choose clock step.next (index + 1) trace ((h, reply) :: replies) (rest reply)

/-- Use the first execution and its sample. -/
private def firstReply {β : Type} : Choose β :=
  fun first _ _ visit => visit first (Reply.sample? first.output)

/-- Only a gap may stop instead of supplying a reply. All permitted
replies continue on the successor of the selected execution. -/
private def anyReply : Choose Prop :=
  fun first others permits visit =>
    ∃ step ∈ first :: others,
      match Reply.sample? step.output with
      | none => visit step none
      | some _ => ∃ reply, Reply.Allowed permits step.output reply ∧ visit step (some reply)

/-- Run the model's first traversal. By default the program starts with no handles or files
and no clock. To resume, pass the previous run's system and next index with the same clock. -/
def run {α : Type} (program : SqliteProgram α) (system : SqliteSystem := Model.SqliteSystem.empty)
    (clock : Option Clock := none) (index : Nat := 0) : SqliteRun α :=
  evaluate id firstReply clock system index [] [] program

/-- Follow every represented statement successor, with the first traversal first.
Each successor supplies one sampled reply and its corresponding system.
This does not enumerate every permitted row order or choice. A stopped path keeps its reason.
Use {name}`run` for one example when enumeration would be expensive. -/
def runAll {α : Type} (program : SqliteProgram α) (system : SqliteSystem := Model.SqliteSystem.empty)
    (clock : Option Clock := none) (index : Nat := 0) : List (SqliteRun α) :=
  evaluate (fun result => [result]) (fun first others _ visit =>
    (first :: others).flatMap fun step => visit step (Reply.sample? step.output))
    clock system index [] [] program

/-- Every permitted execution, including a stop. A continuation receives any
allowed reply from the selected handle and uses its matching system.
Use {name}`run` for one sample and {name}`runAll` for samples of all represented successors.
Use {lit}`unfold Branch` to inspect the relation. It stays folded during elaboration
so that applying a theorem does not evaluate the whole program. -/
@[irreducible] def Branch {α : Type} (program : SqliteProgram α) (system : SqliteSystem)
    (clock : Option Clock) (index : Nat) (result : SqliteRun α) : Prop :=
  evaluate (· = result) anyReply clock system index [] [] program

/-- For every trace prefix, following the first execution gives a permitted result.
Proof sketch: induct on the program and use sample membership on the selected handle. -/
private theorem evaluate_first {α : Type} (program : SqliteProgram α) (system : SqliteSystem)
    (clock : Option Clock) (index : Nat) (trace : List (Int × Output)) (replies : List (Int × Reply)) :
    evaluate (· = evaluate id firstReply clock system index trace replies program)
      anyReply clock system index trace replies program := by
  induction program generalizing system index trace replies with
  | pure _ => rfl
  | openHandle h file _ ih =>
    simp only [evaluate]
    cases system.openConnection h file with
    | error _ => rfl
    | ok next => exact ih next _ _ _
  | closeHandle h _ ih =>
    simp only [evaluate]
    cases system.close h with
    | error _ => rfl
    | ok next => exact ih next _ _ _
  | exec h stmt params rest ih =>
    simp only [evaluate]
    cases (system.sessionCoverage h runContext clock index stmt params).1 with
    | ended reason => exact ⟨⟨.unmodeled reason, system⟩, List.mem_cons_self, rfl⟩
    | continued output next others =>
      simp only [anyReply, firstReply]
      refine ⟨⟨output, next⟩, List.mem_cons_self, ?_⟩
      dsimp only
      cases sample : Reply.sample? output with
      | none => rfl
      | some reply => exact ⟨reply, Reply.sample_allowed _ _ sample, ih reply next _ _ _⟩

/-- Every sample produced by {name}`run` is a permitted execution.
Proof sketch: apply the first-execution lemma at the empty trace. -/
theorem Branch.actual {α : Type} (program : SqliteProgram α) (system : SqliteSystem)
    (clock : Option Clock) (index : Nat) :
    program.Branch system clock index (program.run system clock index) := by
  unfold Branch
  exact evaluate_first program system clock index [] []

end SqliteProgram
end Belay.Sqlite
