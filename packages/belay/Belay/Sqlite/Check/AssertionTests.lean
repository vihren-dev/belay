import Belay.Sqlite.Check.Sufficient
import Belay.Sqlite.Check.ProgramTests
import Belay.Sqlite.Claims.Assertions
import Belay.Sqlite.Claims.ReplySingleton

set_option doc.verso true

/-! Compiled query tests decide row properties on listed outputs. At a permitted output,
a failing sample refutes the property and a passing sample leaves it undecided. -/

namespace Belay.Sqlite
open Model Check

/-- Test a row property on the result of an output. A listed output gives a definite
answer. A permitted sample refutes the claim when it fails the property. When it passes,
the other results still need a proof. -/
instance Output.testResult (permits property : Bags.Ranked (List Value) → Prop)
    [DecidablePred property] (out : Output) : SufficientTest (out.returnsResult permits property) :=
  match out with
  | .rows r => SufficientTest.ofDecidable (property r)
  | .oneOf rs => SufficientTest.ofDecidable (rs ≠ [] ∧ ∀ r ∈ rs, property r)
  | .permitted r =>
    if h : property r then ⟨.undecided, by simp, by simp⟩
    else ⟨.fails, by simp, fun _ claim => h claim.1⟩
  | .done _ | .error _ | .unmodeled _ => SufficientTest.ofDecidable False

/-- The test of a decidable proposition always gives a definite answer.
Proof sketch: split on its decision. -/
private theorem decided_exact (p : Prop) [Decidable p] :
    (SufficientTest.ofDecidable p).outcome ≠ .undecided := by
  change (if p then TestOutcome.holds else .fails) ≠ _
  split <;> decide

/-- For every predicate and decidable property, the result test gives a definite answer
on any output that lists its results. Proof sketch: each listed case uses its decision. -/
theorem Output.testResult_exact (permits property : Bags.Ranked (List Value) → Prop)
    [DecidablePred property] (out : Output) (listed : out.isPermitted = false) :
    (Output.testResult permits property out).outcome ≠ .undecided := by
  cases out <;> first | exact decided_exact _ | contradiction

/-- The compiled test of {name}`Run.returnsResult` for a decidable row property. For example,
use a nonzero row count to check row presence. A run with no value or with other than one
output fails. A run with one output uses {name}`Output.testResult`. -/
instance Run.testResult {α : Type} (run : Run α)
    (property : Bags.Ranked (List Value) → Prop) [DecidablePred property] :
    SufficientTest (run.returnsResult property) := by
  unfold Run.returnsResult
  refine @SufficientTest.and _ _ (SufficientTest.ofDecidable (run.value.isSome = true)) ?_
  cases run.outputs with
  | nil => exact SufficientTest.ofDecidable False
  | cons out rest =>
    cases rest with
    | nil => exact Output.testResult _ _ out
    | cons _ _ => exact SufficientTest.ofDecidable False

/-- For every run and decidable row property, if every output lists its results,
{name}`Run.testResult` gives a definite answer. Proof sketch: inspect the value and outputs.
Only a singleton needs {name}`Output.testResult_exact`. -/
theorem Run.testResult_exact {α : Type} (run : Run α)
    (property : Bags.Ranked (List Value) → Prop) [DecidablePred property]
    (listed : ∀ out ∈ run.outputs, out.isPermitted = false) :
    (run.testResult property).outcome ≠ .undecided := by
  rcases run with ⟨v, outputs, permits, db, start, transaction, fk, triggers⟩
  cases outputs with
  | nil => cases v <;> exact (by decide : TestOutcome.fails ≠ .undecided)
  | cons out rest =>
    cases rest with
    | nil =>
      cases v with
      | none => exact (by decide : TestOutcome.fails ≠ .undecided)
      | some _ => exact Output.testResult_exact permits property out (listed out (by simp))
    | cons _ _ => cases v <;> exact (by decide : TestOutcome.fails ≠ .undecided)

/-- Test {name}`Holds` in compiled code. The outcome proves row presence, refutes it,
or leaves it undecided. On listed runs {name}`Run.testResult_exact` excludes undecided. -/
abbrev Holds.test (q : Script) (db : Database) (query : q.isQuery = true := by check_query) :
    SufficientTest (Holds q db query) := (db.run q).testResult (·.toBag.card ≠ 0)

/-- Test {name}`Empty` in compiled code. An empty permitted sample leaves the claim
undecided. A nonempty sample refutes it. For listed runs use {name}`Run.testResult_exact`. -/
abbrev Empty.test (q : Script) (db : Database) (query : q.isQuery = true := by check_query) :
    SufficientTest (Empty q db query) := (db.run q).testResult (·.toBag.card = 0)

/-- Test {name}`Fails` in compiled code. Every output gives a definite answer, because
the error claim checks only the output tag and the result code. -/
abbrev Fails.test (q : Script) (db : Database) (query : q.isQuery = true := by check_query) :
    SufficientTest (Fails q db query) := SufficientTest.ofDecidable _

/-- For every query and database, {name}`Fails.test` gives a definite answer.
Proof sketch: use the decision of the error claim. -/
theorem Fails.test_exact (q : Script) (db : Database) (query : q.isQuery = true) :
    (Fails.test q db query).outcome ≠ .undecided := decided_exact _

end Belay.Sqlite

/-! The kernel decisions for program claims use classical logic at a permitted output.
These compiled screens use one sample per listed ranking. Unchecked arrangements
leave a passing sample undecided. -/

namespace Belay.Sqlite.Check

open Belay.Sqlite Model

/-- Test the predicate on each member of a list. A failing member refutes the claim, even
when another member has an undecided test. The empty list satisfies the claim. -/
@[instance_reducible] private def SufficientTest.allMem {α : Type} {p : α → Prop}
    (test : ∀ a, SufficientTest (p a)) :
    (items : List α) → SufficientTest (∀ a ∈ items, p a)
  | [] => (SufficientTest.ofDecidable True).transfer (by simp)
  | a :: rest => (@SufficientTest.and _ _ (test a) (allMem test rest)).transfer
      (by simp only [List.forall_mem_cons])

/-- A failing sample witnesses a counterexample. An affirmative answer
requires a unique arrangement. No permutation enumeration is needed. -/
@[instance_reducible] private def SufficientTest.arrangements (p : Reply → Prop)
    (test : ∀ reply, SufficientTest (p reply)) (r : Bags.Ranked (List Value)) :
    SufficientTest (∀ xs, r.arrange xs → p (.rows xs)) := by
  let sample := test (.rows (sampleRows r))
  if unique : r.uniqueRows then
    refine sample.transfer ⟨?_, fun all => all _ (arrange_sampleRows r)⟩
    intro holds xs arranged
    have same := (Reply.allowed_rows_iff_of_unique (permits := fun _ => False)
      unique (.rows xs)).mp arranged
    exact same.symm ▸ holds
  else if fails : sample.outcome = .fails then
    exact ⟨.fails, by simp, fun _ all => sample.false_of_outcome fails (all _ (arrange_sampleRows r))⟩
  else exact ⟨.undecided, by simp, by simp⟩

/-- Check each listed ranking using its sample and a proof of uniqueness.
A permitted result has additional choices, so its sample can only refute. -/
@[instance_reducible] def SufficientTest.choices (permits : Bags.Ranked (List Value) → Prop)
    (p : Reply → Prop) (test : ∀ reply, SufficientTest (p reply)) (out : Output) :
    SufficientTest (Reply.Checked permits p out) :=
  match out with
  | .done n => test (.done n)
  | .error code => test (.error code)
  | .rows r => arrangements p test r
  | .oneOf [] | .unmodeled _ => ofDecidable False
  | .oneOf (r :: rs) => allMem (arrangements p test) (r :: rs)
  | .permitted r => @SufficientTest.and _ _ (arrangements p test r) ⟨.undecided, by simp, by simp⟩

/-- Test {name}`Sql.check` from the supplied context. A pure program uses the test of its
postcondition. A stopped branch fails. Each sample tests the continuation from its next context.
A failed sample refutes the check. Success requires coverage of every branch. -/
instance SufficientTest.check {α : Type} (prog : Sql α) (post : α → ExecutionContext → Prop)
    [tests : ∀ v s, SufficientTest (post v s)] (state : ExecutionContext) :
    SufficientTest (prog.check post state) :=
  match prog with
  | .pure v => (tests v state).transfer (Sql.check_pure _ _ _).symm
  | .exec st vs rest =>
    match step : runScriptStep runContext state.clock state.index state.connection st vs with
    | .ended _ =>
      (ofDecidable False).transfer (iff_false_intro (Sql.check_stopped step post)).symm
    | .continued actual conn others =>
      (allMem (fun (found : StatementExecution) =>
        choices (runScriptPermits runContext state.clock state.index state.connection st vs)
          (fun out => (rest out).check post (state.next found.output out found.next))
          (fun out => check (rest out) post (state.next found.output out found.next)) found.output)
        (RunStep.continued actual conn others).executions).transfer
          (by rw [Sql.check_exec, step])
termination_by structural prog

/-- Test {name}`Sql.SucceedsFrom` by checking that the final trace has no error, starting
with an empty trace. The proof uses {name}`Sql.check_allOk_iff`. -/
instance SufficientTest.succeedsFrom {α : Type} (prog : Sql α) (clock : Option Clock) (index : Nat)
    (connection : Connection) : SufficientTest (prog.SucceedsFrom clock index connection) :=
  let state : ExecutionContext := ⟨clock, index, connection, [], []⟩
  (check prog (fun _ final => final.outputs.allOk = true) state).transfer
    (by simpa only [state, List.allOk, List.all_nil, true_and] using prog.check_allOk_iff state)

/-- Test {name}`Migration.Domain` at this context. Both the precondition and the migration
must pass. A failure of either test excludes the context. -/
instance SufficientTest.domain {μ : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (state : ExecutionContext) [SufficientTest (pre state)] :
    SufficientTest (Migration.Domain migration pre state) :=
  inferInstanceAs (SufficientTest (pre state ∧
    migration.SucceedsFrom state.clock state.index state.connection))

end Belay.Sqlite.Check

namespace Belay.Sqlite

/-- What a report shows of a run: whether the program returned a value, and the outputs of its statements. -/
def Sql.runSummary {α : Type} (program : Sql α) (state : ExecutionContext) : Bool × List Reply :=
  let run := program.runFrom state.clock state.index state.connection
  (run.value.isSome, run.replies)

/-- The check of a program at one run: the actual run of the program from the context must return a value that
satisfies the postcondition at the context that the run reaches. This is the check of {name}`Sql.check`
restricted to the actual branch, so a failure here is a failure of that check. -/
def Sql.checkActual {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    (state : ExecutionContext) : Prop :=
  match (program.runFrom state.clock state.index state.connection).value with
  | none => False
  | some value => post value (state.finish (program.runFrom state.clock state.index state.connection))

/-- The check of the actual run is decidable when the postcondition is. -/
instance Sql.decidableCheckActual {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    [∀ value state, Decidable (post value state)] (state : ExecutionContext) :
    Decidable (program.checkActual post state) := by
  unfold Sql.checkActual
  split <;> infer_instance

end Belay.Sqlite

/-! The counterexample screen reads row assertions in one or two execution contexts.
These instances use the compiled result test at the observation that each assertion specifies. -/

namespace Belay.Sqlite.Check

open Belay.Sqlite Model

/-- Test row presence with the result test for a nonzero row count. -/
instance SufficientTest.hasRows (permits : Bags.Ranked (List Value) → Prop) (out : Output) :
    SufficientTest (out.hasRows permits = true) :=
  (Output.testResult permits (·.toBag.card ≠ 0) out).transfer
    (out.hasRows_iff_returnsResult permits).symm

/-- Test row absence with the result test for a zero row count. -/
instance SufficientTest.hasNoRows (permits : Bags.Ranked (List Value) → Prop) (out : Output) :
    SufficientTest (out.hasNoRows permits = true) :=
  (Output.testResult permits (·.toBag.card = 0) out).transfer
    (out.hasNoRows_iff_returnsResult permits).symm

/-- Test the observed output of the query in this context. A missing output fails. -/
instance SufficientTest.inContext (s : Script) (c : ExecutionContext) (q : s.isQuery = true) :
    SufficientTest (Holds.inContext s c q) := by
  unfold Holds.inContext
  cases s.outputIn c with
  | none => exact SufficientTest.ofDecidable (false = true)
  | some out => exact SufficientTest.hasRows _ out

/-- Test the query on the reached database with its default observation. -/
instance SufficientTest.reached (s : Script) (c : ExecutionContext) (q : s.isQuery = true) :
    SufficientTest (Holds.reached s c q) := inContext s c.defaultObservation q

/-- Test the output observed with the given initial database and execution context. -/
instance SufficientTest.inContextSince (s : Script) (d : Database) (c : ExecutionContext)
    (q : s.isQuery = true) : SufficientTest (Holds.inContextSince s d c q) := hasRows _ _

/-- Test the two-state query with the default observation of the reached database. -/
instance SufficientTest.reachedSince (s : Script) (d : Database) (c : ExecutionContext)
    (q : s.isQuery = true) : SufficientTest (Holds.reachedSince s d c q) :=
  inContextSince s d c.defaultObservation q

open Std.Do

/-- Test the proposition inside a pure assertion, including the postcondition of {name}`andOk`. -/
instance SufficientTest.pureAssertion (p : Prop) [test : SufficientTest p] :
    SufficientTest (SPred.pure p : SPred []).down := test

/-- A pure assertion ignores its state. Test the embedded proposition at any supplied state. -/
instance SufficientTest.pureAt {σ : Type u} (p : Prop) [test : SufficientTest p] (s : σ) :
    SufficientTest ((SPred.pure p : SPred [σ]) s).down := test

end Belay.Sqlite.Check
