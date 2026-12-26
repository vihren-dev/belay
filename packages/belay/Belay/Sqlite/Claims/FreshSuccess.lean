import Belay.Sqlite.Claims.Observations

set_option doc.verso true

/-!
Composition rules for fresh-run triples. The fresh entry (a captured database, a complete
environment, statement index zero and an empty trace) is fixed once at the outer program. Bind,
consequence and conjunction keep it, and an ordinary Std.Do triple about the continuation
serves as a rule inside a fresh run.
-/

namespace Belay.Sqlite
open Std.Do

/-- For every value, precondition and postcondition, a pure program satisfies a fresh triple
exactly when, at each admitted database and complete environment, the postcondition holds for
the value and the unchanged initial context. An unsatisfied precondition requires nothing.
Proof sketch: a pure program checks its postcondition at the starting context. -/
theorem FreshTriple.pure_iff {α : Type} (value : α) (pre : Database → Prop)
    (post : Database → Env → α → ExecutionContext → Prop) :
    FreshTriple (Sql.pure value) pre post ↔
      ∀ db, pre db → ∀ env : Env, env.Complete → post db env value (ExecutionContext.initial db env) := by
  simp only [FreshTriple, Sql.check_pure]

/-- For every program, continuation, precondition and postcondition, a bind satisfies a fresh
triple exactly when the first program does, with the continuation's branch check as its
postcondition. Each continuation starts at the exact reached context of one branch of the first
program and every permitted value. The captured database and environment stay those of the
outer entry. Proof sketch: unfold the fresh triple and apply {name}`Sql.check_bind`. -/
theorem FreshTriple.bind_iff {α β : Type} (program : Sql α) (next : α → Sql β) (pre : Database → Prop)
    (post : Database → Env → β → ExecutionContext → Prop) :
    FreshTriple (program.bind next) pre post ↔
      FreshTriple program pre (fun db env value final => (next value).check (post db env) final) := by
  simp only [FreshTriple, Sql.check_bind]

/-- A fresh triple stays true for a stronger precondition and a weaker postcondition, at the
same program. The stronger precondition must imply the original one for every database. The
weaker postcondition must follow from the original one for every database, environment, value
and context, not only for the ones that a run reaches. Proof sketch: monotonicity of the branch
check ({name}`Sql.check_mono`), after specializing to the stronger precondition. -/
theorem FreshTriple.mono {α : Type} {program : Sql α} {pre stronger : Database → Prop}
    {post weaker : Database → Env → α → ExecutionContext → Prop} (checked : FreshTriple program pre post)
    (entry : ∀ db, stronger db → pre db)
    (follows : ∀ db env value final, post db env value final → weaker db env value final) :
    FreshTriple program stronger weaker := fun db holds env complete =>
  Sql.check_mono (checked db (entry db holds) env complete) (follows db env)

/-- A conjunction of postconditions holds in a fresh triple exactly when both postconditions
do, each at the same admitted databases and complete environments. Proof sketch: the branch
check of a conjunction is the conjunction of the checks ({name}`Sql.check_and`). -/
theorem FreshTriple.and_iff {α : Type} (program : Sql α) (pre : Database → Prop)
    (first second : Database → Env → α → ExecutionContext → Prop) :
    FreshTriple program pre (fun db env value final => first db env value final ∧ second db env value final) ↔
      FreshTriple program pre first ∧ FreshTriple program pre second := by
  constructor
  · intro both
    exact ⟨fun db holds env complete => ((Sql.check_and program (first db env) (second db env) _).mp
        (both db holds env complete)).1, fun db holds env complete =>
        ((Sql.check_and program (first db env) (second db env) _).mp (both db holds env complete)).2⟩
  · rintro ⟨left, right⟩ db holds env complete
    exact (Sql.check_and program (first db env) (second db env) _).mpr
      ⟨left db holds env complete, right db holds env complete⟩

/-- An ordinary Std.Do triple for any context predicate gives a fresh triple when the initial
context of every admitted database and complete environment satisfies that predicate. The
ordinary triple keeps its arbitrary-context meaning, and the entry premise names the contexts
that the fresh run actually reaches. Example: the predicate can require an empty trace, or
{name}`Holds.reached` of a query. Proof sketch: specialize the ordinary triple at the initial
context. -/
theorem FreshTriple.of_triple {α : Type} {program : Sql α} {pre : Database → Prop}
    {entry : Database → Env → ExecutionContext → Prop} {post : Database → Env → α → ExecutionContext → Prop}
    (triple : ∀ db env, ⦃fun state : ExecutionContext => ⌜entry db env state⌝⦄
      program ⦃⇓ value state => ⌜post db env value state⌝⦄)
    (starts : ∀ db, pre db → ∀ env : Env, env.Complete → entry db env (ExecutionContext.initial db env)) :
    FreshTriple program pre post := fun db holds env complete =>
  triple db env _ (starts db holds env complete)

/-- Bind with an ordinary-context specification of the continuation. If the first program
satisfies a fresh triple whose postcondition is the middle predicate, and the continuation
satisfies an ordinary triple for each captured database, environment and value, then the
bind satisfies the fresh triple. The continuation's triple holds at every context that
satisfies the middle predicate, so the reached context of each branch is the premise.
Proof sketch: {name}`FreshTriple.bind_iff`, then apply the ordinary triple to each reached context. -/
theorem FreshTriple.bind_triple {α β : Type} {program : Sql α} {next : α → Sql β}
    {pre : Database → Prop} {middle : Database → Env → α → ExecutionContext → Prop}
    {post : Database → Env → β → ExecutionContext → Prop} (first : FreshTriple program pre middle)
    (continuation : ∀ db env value, ⦃fun state : ExecutionContext => ⌜middle db env value state⌝⦄
      next value ⦃⇓ result state => ⌜post db env result state⌝⦄) :
    FreshTriple (program.bind next) pre post :=
  (FreshTriple.bind_iff program next pre post).mpr
    (FreshTriple.mono first (fun _ holds => holds) (fun db env value final held =>
      continuation db env value final held))

/-! The branches of mapped programs and of sent statements (ADR 0017, S6). Sending statements
does not choose later statements from earlier outputs, so every permitted branch of a
script reaches the connection of its actual run and has as many outputs as that run. -/

open Model

/-- For every function, program and starting inputs, a result is a branch of the mapped
program exactly when it is a branch of the program with the function applied to its value.
Outputs and the final connection stay as they were. Proof sketch: induction on the program;
each step of the mapped program is the step of the program, and only the pure leaf changes. -/
theorem Sql.branch_map_iff {α β : Type} (function : α → β) (program : Sql α) :
    ∀ clock index connection (result : SqlRun β),
      (program.map function).Branch clock index connection result ↔
        ∃ first, program.Branch clock index connection first ∧
          result = { first with value := first.value.map function } := by
  induction program with
  | pure value =>
    intro clock index connection result
    change (Sql.pure (function value)).Branch clock index connection result ↔ _
    rw [Sql.branch_pure_iff]
    constructor
    · rintro rfl
      exact ⟨{ outputs := [], connection, value := some value }, (Sql.branch_pure_iff value _ _ _ _).mpr rfl, rfl⟩
    · rintro ⟨first, branch, rfl⟩
      rw [(Sql.branch_pure_iff value _ _ _ first).mp branch]
      rfl
  | exec statement values rest later =>
    intro clock index connection result
    change (Sql.exec statement values fun output => (rest output).map function).Branch clock index connection
      result ↔ _
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason =>
      rw [Sql.branch_stopped_iff (rest := fun output => (rest output).map function) step]
      constructor
      · rintro (rfl | ⟨found, member, selected, tail, choice, branch, rfl⟩)
        · exact ⟨_, .stopped step, rfl⟩
        obtain ⟨first, firstBranch, rfl⟩ := (later selected _ _ _ tail).mp branch
        exact ⟨_, .covered step member choice firstBranch, rfl⟩
      · rintro ⟨first, branch, rfl⟩
        rcases (Sql.branch_stopped_iff (rest := rest) step first).mp branch with
          rfl | ⟨found, member, selected, tail, choice, tailBranch, rfl⟩
        · exact .inl rfl
        exact .inr ⟨found, member, selected, { tail with value := tail.value.map function }, choice,
          (later selected _ _ _ _).mpr ⟨tail, tailBranch, rfl⟩, rfl⟩
    | continued actual next others =>
      rw [Sql.branch_continued_executions_iff (rest := fun output => (rest output).map function) step]
      constructor
      · rintro ⟨found, member, selected, tail, choice, branch, rfl⟩
        obtain ⟨first, firstBranch, rfl⟩ := (later selected _ _ _ tail).mp branch
        exact ⟨{ first with outputs := found.output :: first.outputs, replies := selected :: first.replies },
          (Sql.branch_continued_executions_iff (rest := rest) step _).mpr
            ⟨found, member, selected, first, choice, firstBranch, rfl⟩, rfl⟩
      · rintro ⟨first, branch, rfl⟩
        obtain ⟨found, member, selected, tail, choice, tailBranch, rfl⟩ :=
          (Sql.branch_continued_executions_iff (rest := rest) step first).mp branch
        exact ⟨found, member, selected, { tail with value := tail.value.map function }, choice,
          (later selected _ _ _ _).mpr ⟨tail, tailBranch, rfl⟩, rfl⟩

/-- For every list of statements with inputs, assume no statement consumes a query
({name}`Syntax.Statement.consumesQuery`). For every clock, index and connection, each branch of
the sent program reaches the connection of the model's script run and has as many outputs as that run. This holds
for every concrete reply, because a step's next connection does not
depend on the chosen output. An INSERT from a query or a CREATE TABLE AS SELECT can reach a
different connection for each order of the input rows. Proof sketch: induction on the statements. A stopping step gives the
same one-output result in both. After a continuing step, which has one execution
({name}`ScriptConditionsWith.single_step`), {name}`Sql.branch_map_iff` reduces the branch to a branch of the
remaining statements. -/
theorem sendStatements_branch_shape (statements : List (Syntax.Statement × List Value)) :
    ∀ clock index connection (result : SqlRun (List Reply)),
      (∀ entry ∈ statements, entry.1.consumesQuery = false) →
      (sendStatements statements).Branch clock index connection result →
        result.connection = (runScriptFrom runContext clock index connection statements).connection ∧
        result.outputs.length = (runScriptFrom runContext clock index connection statements).outputs.length := by
  induction statements with
  | nil =>
    intro clock index connection result _ branch
    obtain rfl := (Sql.branch_pure_iff _ _ _ _ _).mp branch
    exact ⟨rfl, rfl⟩
  | cons head rest later =>
    rcases head with ⟨statement, values⟩
    intro clock index connection result single branch
    have only := ScriptConditionsWith.of_not_insertSelect runContext clock index connection _ single
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason =>
      rcases (Sql.branch_stopped_iff (rest := fun output => (sendStatements rest).map (output :: ·)) step _).mp
        branch with rfl | ⟨found, member, _⟩
      · simp [runScriptFrom, step]
      · rw [partialExecutions_single _ _ _ _ _ _ (single _ List.mem_cons_self)] at member
        contradiction
    | continued output next others =>
      obtain ⟨noOthers, _⟩ := ScriptConditionsWith.single_step only step
      obtain ⟨selected, tail, _, tailBranch, rfl⟩ :=
        (Sql.branch_continued_iff (rest := fun output => (sendStatements rest).map (output :: ·)) step _ noOthers).mp branch
      obtain ⟨first, firstBranch, rfl⟩ := (Sql.branch_map_iff _ _ _ _ _ _).mp tailBranch
      obtain ⟨connectionEq, lengthEq⟩ := later _ _ _ first
        (fun entry mem => single entry (List.mem_cons_of_mem _ mem)) firstBranch
      simp [runScriptFrom, step, connectionEq, lengthEq]

end Belay.Sqlite
