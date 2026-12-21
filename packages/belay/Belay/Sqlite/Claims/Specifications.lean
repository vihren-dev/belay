import Std.Do
import Belay.Sqlite.Claims.ExecutionStep
import Belay.Sqlite.Claims.ProgramSuccess

set_option doc.verso true

/-! SQL specifications define predicate transformers and triples over complete execution contexts.
The laws connect these claims to modeled runs and trace success. -/

namespace Belay.Sqlite
open Std.Do

/-- The modeled-execution predicate transformer over the complete public context.
It checks all branches and rejects an unmodeled stop; SQL errors are governed by the
postcondition. Use the standard triple notation to compose these obligations. -/
def Sql.transformer {α : Type} (program : Sql α) : PredTrans (.arg ExecutionContext .pure) α where
  trans post state := ⟨program.check (fun value state => (post.1 value state).down) state⟩
  conjunctiveRaw first second := by
    apply SPred.bientails.of_eq
    ext state
    exact Sql.check_and program (fun value state => (first.1 value state).down)
      (fun value state => (second.1 value state).down) state

/-- Standard weakest-precondition rules for SQL, over its complete execution context.
Pure and bind follow their branch laws. Operational soundness is proved separately by
{name}`Sql.check_actual`; this instance does not assert the additional WPSound class. -/
instance sqlWPMonad : WPMonad Sql (.arg ExecutionContext .pure) where
  wp := Sql.transformer
  wp_pure value := by
    ext post state
    exact Sql.check_pure value (fun value state => (post.1 value state).down) state
  wp_bind program next := by
    ext post state
    exact Sql.check_bind program next (fun value state => (post.1 value state).down) state

/-- For every SQL triple, context satisfying its precondition and permitted branch,
that branch returns a value and satisfies the postcondition in its complete reached context.
The precondition may constrain arbitrary prefixes, clocks, counters or snapshots.
Proof sketch: unfold the standard triple and specialize its branch transformer. -/
theorem Sql.triple_branch {α : Type} {program : Sql α} {pre : ExecutionContext → Prop}
    {post : α → ExecutionContext → Prop}
    (triple : ⦃fun state => ⌜pre state⌝⦄ program ⦃⇓ value state => ⌜post value state⌝⦄)
    {state : ExecutionContext} (entry : pre state) {result : SqlRun α}
    (branch : program.Branch state.clock state.index state.connection result) :
    ∃ value, result.value = some value ∧ post value (state.finish result) := by
  have checked : program.check post state := triple state entry
  have holds := checked result branch
  cases returned : result.value with
  | none => simp [returned] at holds
  | some value => exact ⟨value, rfl, by simpa [returned] using holds⟩

/-- Every SQL triple holds for the actual interpreter at every context satisfying its
precondition, and that run returns a value. It uses the caller's whole context rather than
a fresh connection. Proof sketch: apply branch soundness to actual-run membership. -/
theorem Sql.triple_actual {α : Type} {program : Sql α} {pre : ExecutionContext → Prop}
    {post : α → ExecutionContext → Prop}
    (triple : ⦃fun state => ⌜pre state⌝⦄ program ⦃⇓ value state => ⌜post value state⌝⦄)
    {state : ExecutionContext} (entry : pre state) :
    ∃ value, (program.runFrom state.clock state.index state.connection).value = some value ∧
      post value (state.finish (program.runFrom state.clock state.index state.connection)) :=
  Sql.triple_branch triple entry (Sql.Branch.actual program _ _ _)

open Belay.Sqlite Model

/-- Every branch remains modeled, has an error-free whole trace, and satisfies the final
property. The whole trace includes the supplied prefix; an error or unmodeled output in
that prefix makes this false.
Use an initial context with an empty trace for a fresh-run success claim. -/
abbrev Sql.andOk {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    (state : ExecutionContext) : Prop :=
  program.check (fun value final => final.outputs.allOk = true ∧ post value final) state

/-- Every branch remains modeled and satisfies the final property if its whole trace is
error-free. An error or unmodeled output in the existing prefix removes the final-property
obligation. Every branch of this program must still remain modeled: a new unmodeled stop
makes the check false. Use an empty prefix to condition only this fresh run. -/
abbrev Sql.ifOk {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    (state : ExecutionContext) : Prop :=
  program.check (fun value final => final.outputs.allOk = true → post value final) state

/-- Checking an error-free final trace is exactly an error-free prefix and S4 success from
the supplied clock, index and connection. This quantifies both raw and concrete branches.
Proof sketch: induction on the program; the finite step law appends each chosen output,
while S4 success checks its error flag and the same continuations. -/
theorem Sql.check_allOk_iff {α : Type} (program : Sql α) : ∀ state : ExecutionContext,
    program.check (fun _ final => final.outputs.allOk = true) state ↔
      state.outputs.allOk = true ∧ program.SucceedsFrom state.clock state.index state.connection := by
  induction program with
  | pure value => intro state; simp [Sql.check_pure, Sql.SucceedsFrom]
  | exec statement values rest later =>
    intro state
    rw [Sql.check_exec]
    cases step : runScriptStep runContext state.clock state.index state.connection statement values with
    | ended reason => simp [Sql.SucceedsFrom, step]
    | continued output connection others =>
      have continues := runScriptStep_executions_continue step
      try dsimp only
      simp only [Sql.SucceedsFrom, step]
      have each : ∀ found ∈ (RunStep.continued output connection others).executions,
          ((rest found.output).check (fun _ final => final.outputs.allOk = true)
              (state.next found.output found.next) ∧ match found.output with
            | .oneOf alternatives => ∀ rows ∈ alternatives,
              (rest (.rows rows)).check (fun _ final => final.outputs.allOk = true)
                (state.next (.rows rows) found.next)
            | .permitted _ => ∀ rows, runScriptPermits runContext state.clock state.index
                state.connection statement values rows →
              (rest (.rows rows)).check (fun _ final => final.outputs.allOk = true)
                (state.next (.rows rows) found.next)
            | .done _ | .rows _ | .error _ | .unmodeled _ => True) ↔
          state.outputs.allOk = true ∧ Sql.ExecutionSucceeds
            (runScriptPermits runContext state.clock state.index state.connection statement values)
            (fun seen => (rest seen).SucceedsFrom state.clock (state.index + 1) found.next) found.output := by
        intro found member
        have endsRun := continues found member
        obtain ⟨seen, next⟩ := found
        simp only at endsRun ⊢
        unfold Sql.ExecutionSucceeds
        have nextOk (chosen : Output) : (state.next chosen next).outputs.allOk = true ↔
            state.outputs.allOk = true ∧ chosen.isError = false ∧ chosen.endsRun = false := by
          simp only [ExecutionContext.next, List.allOk, List.all_append, List.all_cons,
            List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
        simp only [later, nextOk]
        cases seen <;> simp_all [ExecutionContext.next, Output.isError, Output.endsRun, and_assoc]
      constructor
      · intro all
        have ownMember : ({ output, next := connection } : StatementExecution) ∈
            (RunStep.continued output connection others).executions := by simp [RunStep.executions]
        have own := (each _ ownMember).1 (all _ ownMember)
        exact ⟨own.1, fun found member => ((each found member).1 (all found member)).2⟩
      · rintro ⟨prefixOk, all⟩ found member
        exact (each found member).2 ⟨prefixOk, all found member⟩

/-- Total success with a true final property is exactly the prefix condition and S4 success
from this full context. Proof sketch: remove the true conjunct and apply the trace theorem. -/
theorem Sql.andOk_true_iff {α : Type} (program : Sql α) (state : ExecutionContext) :
    program.andOk (fun _ _ => True) state ↔ state.outputs.allOk = true ∧
      program.SucceedsFrom state.clock state.index state.connection := by
  simpa [Sql.andOk] using program.check_allOk_iff state

/-- At an empty prefix, total success with a true final property is exactly S4 success at
the same clock, index and full connection. Proof sketch: the empty trace is error-free. -/
theorem Sql.andOk_empty_iff {α : Type} (program : Sql α) (state : ExecutionContext)
    (empty : state.outputs = []) : program.andOk (fun _ _ => True) state ↔
      program.SucceedsFrom state.clock state.index state.connection := by
  simpa [empty, List.allOk] using program.andOk_true_iff state

/-- Total success implies the conditional policy at the same context for every final
property. Proof sketch: each branch's conjunction implies the corresponding implication. -/
theorem Sql.andOk_ifOk {α : Type} {program : Sql α} {post : α → ExecutionContext → Prop}
    {state : ExecutionContext} (total : program.andOk post state) : program.ifOk post state :=
  Sql.check_mono total (fun _ _ both _ => both.2)

/-- Across all databases satisfying a predicate and every complete environment, fresh
true-postcondition total success is exactly S4's universal success claim. An unsatisfied
database predicate imposes no obligation. Proof sketch: apply the empty-prefix bridge at
each initial context; no default environment replaces the quantified environment. -/
theorem Sql.andOk_complete_iff {α : Type} (program : Sql α) (predicate : Database → Prop) :
    (∀ db, predicate db → ∀ env : Env, env.Complete →
      program.andOk (fun _ _ => True) (ExecutionContext.initial db env)) ↔ Succeeds program predicate := by
  constructor
  · intro checked db holds env complete
    exact (program.andOk_empty_iff (ExecutionContext.initial db env) rfl).mp (checked db holds env complete)
  · intro success db holds env complete
    exact (program.andOk_empty_iff (ExecutionContext.initial db env) rfl).mpr (success db holds env complete)

open Model Std.Do

/-- Mapping a program's returned value checks exactly the composed postcondition at the
same reached context. Unmodeled stops remain forbidden. Proof sketch: map is bind with pure. -/
theorem Sql.check_map {α β : Type} (program : Sql α) (function : α → β)
    (post : β → ExecutionContext → Prop) (state : ExecutionContext) :
    (program.map function).check post state ↔
      program.check (fun value final => post (function value) final) state := by
  rw [← Sql.bind_pure_map, Sql.check_bind]
  simp only [Sql.check_pure]

/-- Sending an empty script checks the empty returned output list at the unchanged context.
Proof sketch: the empty sender is pure. -/
theorem check_send_empty (post : List Output → ExecutionContext → Prop) (state : ExecutionContext) :
    (send (⟨[]⟩ : Script)).check post state ↔ post [] state := Sql.check_pure [] post state

/-- Sending appended scripts checks the first script, then the second from each exact
reached context. The returned output lists concatenate. Errors can continue and unmodeled
stops cannot. Proof sketch: send-append is bind followed by mapping concatenation. -/
theorem check_send_append (first second : Script) (post : List Output → ExecutionContext → Prop)
    (state : ExecutionContext) :
    (send (first ++ second)).check post state ↔
      (send first).check (fun before reached =>
        (send second).check (fun after final => post (before ++ after) final) reached) state := by
  rw [send_append]
  change ((send first).bind (fun before => (send second).bind
    (fun after => .pure (before ++ after)))).check post state ↔ _
  simp only [Sql.check_bind, Sql.check_pure]

/-- A one-statement query checks its converted result for every raw or concrete output of
every execution of the step, using the full next context of that execution. SQL errors become Except errors; an unmodeled
step fails. Proof sketch: unfold query and apply the execution-step and pure rules. -/
theorem check_query (script : Script) (one : script.statements.length = 1)
    (post : Except Nat (List (List Value)) → ExecutionContext → Prop) (state : ExecutionContext) :
    (query script one).check post state ↔
      let (statement, values) := script.statements[0]'(by rw [one]; exact Nat.one_pos)
      match runScriptStep runContext state.clock state.index state.connection statement values with
      | .ended _ => False
      | .continued actual connection others =>
        ∀ found ∈ (RunStep.continued actual connection others).executions, ∀ selected,
          OutputChoice
              (runScriptPermits runContext state.clock state.index state.connection statement
                  values) found.output selected →
            post (queryResult selected) (state.next selected found.next) := by
  unfold query
  generalize selected : script.statements[0] = entry
  rcases entry with ⟨statement, values⟩
  dsimp only
  split
  · rename_i reason step
    exact iff_false_intro (Sql.check_stopped step post)
  · rename_i actual connection others step
    rw [Sql.check_continued step]
    simp only [Sql.check_pure]

/-- Single-value checking is query checking with its existing conversion: an error or a
result other than one row of one column becomes none. It preserves the query's full trace
and context. Proof sketch: single maps query using singleValue. -/
theorem check_single (script : Script) (one : script.statements.length = 1)
    (post : Option Value → ExecutionContext → Prop) (state : ExecutionContext) :
    (single script one).check post state ↔
      (query script one).check (fun rows final => post (singleValue rows) final) state :=
  Sql.check_map (query script one) singleValue post state

/-- The arbitrary checked postcondition for a sent script supplies a standard triple.
This rule works for BEGIN, COMMIT and ROLLBACK without resetting contexts or handling errors
implicitly. Proof sketch: the standard transformer is exactly the public branch check. -/
@[spec] theorem send_spec (script : Script) (post : List Output → ExecutionContext → Prop) :
    ⦃fun state => ⌜(send script).check post state⌝⦄ send script
      ⦃⇓ value state => ⌜post value state⌝⦄ := fun _ checked => checked

/-- A one-statement query's branch check supplies its standard triple for any postcondition.
Use {name}`check_query` to discharge the actual step and every selected output.
Proof sketch: the standard transformer unfolds to the given branch check. -/
@[spec] theorem query_spec (script : Script) (one : script.statements.length = 1)
    (post : Except Nat (List (List Value)) → ExecutionContext → Prop) :
    ⦃fun state => ⌜(query script one).check post state⌝⦄ query script one
      ⦃⇓ value state => ⌜post value state⌝⦄ := fun _ checked => checked

/-- A single-value query's branch check supplies its standard triple for any postcondition.
Use {name}`check_single` to retain the existing error conversion.
Proof sketch: the standard transformer unfolds to the given branch check. -/
@[spec] theorem single_spec (script : Script) (one : script.statements.length = 1)
    (post : Option Value → ExecutionContext → Prop) :
    ⦃fun state => ⌜(single script one).check post state⌝⦄ single script one
      ⦃⇓ value state => ⌜post value state⌝⦄ := fun _ checked => checked

end Belay.Sqlite
