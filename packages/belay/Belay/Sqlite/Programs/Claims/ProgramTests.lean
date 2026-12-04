import Belay.Sqlite.Programs.Claims.SufficientTest
import Belay.Sqlite.Programs.Reasoning.MigrationPattern

set_option doc.verso true

/-! The kernel decisions for program claims use classical logic at a permitted output.
These compiled tests visit each branch once to check a postcondition, success or migration domain. -/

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

/-- Test the raw output and each listed choice. A permitted output has additional choices
that the test cannot enumerate. Its raw continuation can still refute the claim. -/
@[instance_reducible] def SufficientTest.choices (permits : Bags.Ranked (List Value) → Prop)
    (p : Output → Prop)
    (test : ∀ out, SufficientTest (p out)) (out : Output) :
    SufficientTest (∀ selected, OutputChoice permits out selected → p selected) :=
  let extras : SufficientTest (match out with
      | .oneOf rs => ∀ r ∈ rs, p (.rows r)
      | .permitted _ => ∀ r, permits r → p (.rows r)
      | .done _ | .rows _ | .error _ | .unmodeled _ => True) :=
    match out with
    | .oneOf rs => allMem (fun r => test (.rows r)) rs
    | .permitted _ => ⟨.undecided, by simp, by simp⟩
    | .done _ | .rows _ | .error _ | .unmodeled _ => ofDecidable True
  (@SufficientTest.and _ _ (test out) extras).transfer (OutputChoice.forall_iff permits out p).symm

/-- Test {name}`Sql.check` from the supplied context. A pure program uses the test of its
postcondition. A stopped branch fails. Each continuing branch tests the continuation from its
next context. Every branch must hold, and any failing branch refutes the check. -/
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
          (fun out => (rest out).check post (state.next out found.next))
          (fun out => check (rest out) post (state.next out found.next)) found.output)
        (RunStep.continued actual conn others).executions).transfer
          (Sql.check_continued step post).symm
termination_by structural prog

/-- Test {name}`Sql.SucceedsFrom` by checking that the final trace has no error, starting
with an empty trace. The proof uses {name}`Sql.check_allOk_iff`. -/
instance SufficientTest.succeedsFrom {α : Type} (prog : Sql α) (clock : Option Clock) (index : Nat)
    (connection : Connection) : SufficientTest (prog.SucceedsFrom clock index connection) :=
  let state : ExecutionContext := ⟨clock, index, connection, []⟩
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
