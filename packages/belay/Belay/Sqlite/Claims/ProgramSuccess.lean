import Belay.Sqlite.Claims.PermittedDecision
import Belay.Sqlite.Claims.Queries
import Belay.Sqlite.Program.RunLaws

set_option doc.verso true

namespace Belay.Sqlite
section

open Belay.Sqlite.Model

/-- The environment supplies a clock and knows each of the three counters. Their values are
unrestricted. For example, {lean}`{ Env.atTime 0 with counters := Counters.newConnection }`
is complete. Success quantifies over these environments so that a missing input does not
make an otherwise modeled statement stop. -/
def Env.Complete (env : Env) : Prop :=
  env.clock.isSome = true ∧ env.counters.changes.isSome = true ∧
    env.counters.totalChanges.isSome = true ∧ env.counters.lastInsertRowid.isSome = true

/-- The condition on one execution of a continuing statement: its output is no error, and the
continuation succeeds on that output. If the output is {name}`Output.oneOf`, the continuation must also
succeed on {name}`Output.rows` for every listed result; an empty list adds no such requirement. If
the output is {name}`Output.permitted`, the continuation must also succeed on {name}`Output.rows`
of every result that {lit}`permits` holds for (ADR 0035 D9, rule (p2)).
For example, the output {lean}`Output.done 1` needs only that the continuation succeeds on it. -/
def Sql.ExecutionSucceeds (permits : Bags.Ranked (List Value) → Prop) (continuation : Output → Prop)
    (output : Output) : Prop :=
  output.isError = false ∧ continuation output ∧
    match output with
    | .oneOf results => ∀ rows ∈ results, continuation (.rows rows)
    | .permitted _ => ∀ rows, permits rows → continuation (.rows rows)
    | .done _ | .rows _ | .error _ | .unmodeled _ => True

/-- The program succeeds from this connection, clock and statement index:

* A pure program always succeeds.
* A statement that ends the run never succeeds.
* A continuing statement succeeds when each of its executions
  ({name}`RunStep.executions`) does ({name}`Sql.ExecutionSucceeds`): it has no error, and the
  continuation, from the connection of that execution, succeeds on its output, on every listed
  result if the output is {name}`Output.oneOf`, and on every result that {name}`runScriptPermits`
  holds for if the output is {name}`Output.permitted`.

Every continuation uses the next statement index and the exact connection left by the
execution. This primitive also accepts incomplete environments. Use {lit}`Succeeds` for a
claim over every database and complete environment. -/
def Sql.SucceedsFrom {α : Type} (clock : Option Clock) (index : Nat) (connection : Connection) : Sql α → Prop
  | .pure _ => True
  | .exec statement values rest =>
    match runScriptStep runContext clock index connection statement values with
    | .ended _ => False
    | .continued output next others =>
      ∀ found ∈ (RunStep.continued output next others).executions,
        Sql.ExecutionSucceeds (runScriptPermits runContext clock index connection statement values)
          (fun seen => (rest seen).SucceedsFrom clock (index + 1) found.next) found.output

/-- For a continuing statement with no further execution ({lit}`others = []`, as for every statement
that is no INSERT from a query), success is the condition on its one execution, the model's own,
with the output and connection of the step. Proof sketch: the executions of the step are that one
execution ({name}`RunStep.executions`). -/
theorem Sql.succeedsFrom_continued {α : Type} {clock : Option Clock} {index : Nat} {connection : Connection}
    {statement values} {rest : Output → Sql α} {output next others}
    (step : runScriptStep runContext clock index connection statement values = .continued output next others)
    (single : others = []) :
    (Sql.exec statement values rest).SucceedsFrom clock index connection ↔
      Sql.ExecutionSucceeds (runScriptPermits runContext clock index connection statement values)
        (fun seen => (rest seen).SucceedsFrom clock (index + 1) next) output := by
  subst single
  simp only [Sql.SucceedsFrom, step, RunStep.executions, List.mem_singleton, forall_eq]

/-- For every database satisfying the arbitrary predicate, and every complete environment,
the script or program succeeds on every branch ({name}`Sql.SucceedsFrom`). A predicate that
no database satisfies requires nothing. For example, use {lean}`fun _ : Database => True`
for an unconditional claim, or a predicate about the catalog when SQL cannot express it.
The {lit}`succeeds where` notation supplies a query predicate as a convenience. -/
def Succeeds {σ α : Type} [Runnable σ α] (program : σ) (predicate : Database → Prop) : Prop :=
  ∀ db, predicate db → ∀ env : Env, env.Complete →
    (Runnable.toSql program).SucceedsFrom env.clock 0 (db.raw.connection env.counters)

/-- For every script or program and predicates, success under the first predicate implies
success under any predicate that implies it. Proof sketch: apply the given implication at
each database, then reuse the same complete environment and branch proof. -/
theorem Succeeds.mono {σ α : Type} [Runnable σ α] {program : σ} {first second : Database → Prop}
    (success : Succeeds program first) (implies : ∀ db, second db → first db) :
    Succeeds program second := fun db holds env complete => success db (implies db holds) env complete

/-- For every value and database predicate, a pure program succeeds: it sends no statement.
Proof sketch: its branch predicate is {lean}`True` in every environment. -/
theorem Succeeds.pure {α : Type} (value : α) (predicate : Database → Prop) :
    Succeeds (Sql.pure value) predicate := fun _ _ _ _ => True.intro

/-- For every script and predicate, sending the script succeeds exactly when the script
succeeds. Proof sketch: the {name}`Runnable` instance for scripts is {name}`send`. -/
theorem Succeeds.send_iff (script : Script) (predicate : Database → Prop) :
    Succeeds (send script) predicate ↔ Succeeds script predicate := Iff.rfl

/-- For every program and predicate, one database satisfying the predicate and one complete
environment where a branch fails refute success. Proof sketch: instantiate the universal
success claim with that database and environment. -/
theorem Succeeds.not_of_failure {α : Type} {program : Sql α} {predicate : Database → Prop}
    {db : Database} {env : Env} (holds : predicate db) (complete : env.Complete)
    (failure : ¬ program.SucceedsFrom env.clock 0 (db.raw.connection env.counters)) :
    ¬ Succeeds program predicate := fun success => failure (success db holds env complete)

/-- The condition {name}`Sql.ExecutionSucceeds` is decidable when the continuation is: in the
kernel for each output but {name}`Output.permitted`, whose condition quantifies over results that
are not listed. That case uses classical logic, so the instance is not compiled;
use {lit}`Check.SufficientTest.succeedsFrom` in compiled code. -/
noncomputable instance Sql.decidableExecutionSucceeds (permits : Bags.Ranked (List Value) → Prop)
    (continuation : Output → Prop) [DecidablePred continuation] (output : Output) :
    Decidable (Sql.ExecutionSucceeds permits continuation output) := by
  unfold Sql.ExecutionSucceeds
  cases output <;> dsimp
  case permitted => exact PermittedResults.decideClassically _
  all_goals infer_instance

/-- Success from a fixed connection is decidable: each statement has finitely many executions, each
with one actual output and finitely many listed alternatives. Use {lit}`decide +kernel` on a concrete
program and state. At a step whose output is {name}`Output.permitted` the decision is classical, so
{lit}`decide` does not close such a goal: prove it by hand over {name}`runScriptPermits`. -/
noncomputable instance Sql.decidableSucceedsFrom {α : Type} (clock : Option Clock) (index : Nat)
    (connection : Connection) (program : Sql α) : Decidable (program.SucceedsFrom clock index connection) :=
  match program with
  | .pure _ => isTrue True.intro
  | .exec statement values rest => by
      simp only [Sql.SucceedsFrom]
      split
      · infer_instance
      · rename_i output next others step
        letI (found : StatementExecution) (seen : Output) :=
          Sql.decidableSucceedsFrom clock (index + 1) found.next (rest seen)
        exact List.decidableBAll _ _
termination_by structural program

open Belay.Sqlite Belay.Sqlite.Model

/-- For every output list, {name}`List.allOk` is true exactly when every member is neither
an error nor an output that ends a run. Proof sketch: expand the Boolean list check. -/
theorem List.allOk_iff (outputs : List Output) :
    outputs.allOk = true ↔ ∀ output ∈ outputs, output.isError = false ∧ output.endsRun = false := by
  simp [List.allOk]

/-- For every program, clock, index and connection, success on every branch implies that
the actual run's outputs have no error and none ends the run. Proof sketch: induction on
the program. A successful step continues without error, and its actual-output continuation
is one of the branches required to succeed. -/
theorem Sql.SucceedsFrom.allOk {α : Type} (program : Sql α) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      program.SucceedsFrom clock index connection →
        (program.runFrom clock index connection).outputs.allOk = true := by
  induction program with
  | pure value => intro clock index connection _; rfl
  | exec statement values rest later =>
    intro clock index connection success
    simp only [Sql.runFrom]
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason => simp [Sql.SucceedsFrom, step] at success
    | continued output next others =>
      simp only [Sql.SucceedsFrom, step] at success
      replace success := success { output, next } (by simp [RunStep.executions])
      unfold Sql.ExecutionSucceeds at success
      have continues := (runScriptStep_continued step).2
      have tail := later output clock (index + 1) next success.2.1
      simpa [List.allOk, success.1, continues] using tail

/-- For every successful script or program, every database satisfying its predicate, and
every complete environment, all outputs of the actual public run are successful.
Proof sketch: {name}`Sql.SucceedsFrom.allOk` covers the actual continuation, and
{name}`Sql.run_outputs` identifies the public output field. -/
theorem Succeeds.allOk {σ α : Type} [Runnable σ α] {program : σ} {predicate : Database → Prop}
    (success : Succeeds program predicate) {db : Database} (holds : predicate db)
    {env : Env} (complete : env.Complete) : (db.run program env).outputs.allOk = true := by
  change ((Runnable.toSql program).run db env).outputs.allOk = true
  rw [Sql.run_outputs]
  exact Sql.SucceedsFrom.allOk _ _ _ _ (success db holds env complete)

/-- For every function, program, clock, index and connection, mapping the final value leaves
success unchanged. Proof sketch: induction on the program; each statement has the same
output and every actual or alternative continuation has the induction equivalence. -/
theorem Sql.succeedsFrom_map {α β : Type} (function : α → β) (program : Sql α) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection),
      (program.map function).SucceedsFrom clock index connection ↔
        program.SucceedsFrom clock index connection := by
  induction program with
  | pure value => intro clock index connection; rfl
  | exec statement values rest later =>
    intro clock index connection
    simp only [Sql.map, Sql.SucceedsFrom]
    split
    · rfl
    · rename_i output next others step
      simp only [later]

end

open Lean Elab Term

/-- Success of a program, with an optional schema and an optional SQL guard.

- {lit}`program succeeds` means {name}`Succeeds` on every database: the predicate is always true.
- {lit}`program succeeds on shop` covers every database with the catalog of the database {lit}`shop`
  ({name}`Database.HasCatalog`), for example {lit}`makeStrict succeeds on shop`.
- {lit}`program succeeds where query` covers every database on which the SQL guard holds
  ({name}`Holds`). The guard must be exactly one read-only statement.
- {lit}`program succeeds on shop where query` needs both the catalog and the guard.

Use the form without {lit}`on` when the claim must hold whatever the schema is. For any other
premise, write {name}`Succeeds` with a predicate. -/
syntax:20 (name := succeedsTerm) term:21 " succeeds" (" on " term:21)? (" where " term:21)? : term

/-- Elaborate success through {name}`Succeeds`, {name}`Database.HasCatalog` and {name}`Holds`.
Generated query checks use the guard's source position so an invalid guard points to its text. -/
@[term_elab succeedsTerm]
def elabSucceeds : TermElab := fun term expectedType => do
  match term with
  | `($program succeeds on $schema where $query) => withRef query do
    elabTerm (← `(Succeeds $program (fun db => Database.HasCatalog db $schema ∧ Holds $query db))) expectedType
  | `($program succeeds on $schema) =>
    elabTerm (← `(Succeeds $program (fun db => Database.HasCatalog db $schema))) expectedType
  | `($program succeeds where $query) => withRef query do
    elabTerm (← `(Succeeds $program (fun db => Holds $query db))) expectedType
  | `($program succeeds) => elabTerm (← `(Succeeds $program (fun _ => True))) expectedType
  | _ => throwUnsupportedSyntax

end Belay.Sqlite
