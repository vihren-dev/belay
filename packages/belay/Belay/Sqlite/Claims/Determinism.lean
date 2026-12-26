import Belay.Sqlite.Claims.ScopedAgreement

set_option doc.verso true

/-! Certify single-branch programs without enumerating arrangements. -/

namespace Belay.Sqlite
open Belay.Sqlite.Model

/-- A conservative test for choice. Even one ranking may admit different lists. -/
def Model.Output.choosesResults : Output → Bool
  | .oneOf _ | .permitted _ => true
  | .rows r => !r.uniqueRows
  | .done _ | .error _ | .unmodeled _ => false

/-- A certified descriptor permits only its sampled reply.
Proof sketch: apply full-prefix uniqueness for rows, and inspect counts and errors. -/
private theorem sample_only {out : Output} (unique : out.choosesResults = false)
    {permits : Bags.Ranked (List Value) → Prop} {x : Reply} (h : Reply.Allowed permits out x) :
    Reply.sample? out = some x := by
  cases out with
  | rows r =>
    simp [Output.choosesResults] at unique
    rw [(Reply.allowed_rows_iff_of_unique unique x).mp h]
    rfl
  | oneOf | permitted => contradiction
  | done | error | unmodeled =>
    cases x <;> simp [Reply.Allowed, Output.Permits, Reply.sample?] at h ⊢ <;> assumption

/-- Whether the program has one branch from the clock, index and connection: every continued step
along the actual run has no further execution ({name}`RunStep.executions` is the one execution of the
step) and gives an output that is not a choice between results. A stopped step has one
branch by itself. The check follows the actual run only; it reads no other branch, because it
shows that there is none. -/
def Sql.hasOneBranch {α : Type} (clock : Option Clock) : Sql α → Nat → Connection → Bool
  | .pure _, _, _ => true
  | .exec statement values rest, index, connection =>
    match runScriptStep runContext clock index connection statement values with
    | .ended _ => true
    | .continued output next others =>
      others.isEmpty && !Model.Output.choosesResults output && (match Reply.sample? output with
        | none => false
        | some x => (rest x).hasOneBranch clock (index + 1) next)

/-- For every program that has one branch from a context, a result is a branch of the program exactly
when it is the actual run. Proof sketch: induction on the program. A pure program and a stopped step
have only their own result. A continued step has no further executions and its output is not a choice
between results, so the only permitted output is the actual one, and the claim for the rest applies. -/
theorem Sql.branch_iff_actual {α : Type} (program : Sql α) :
    ∀ (clock : Option Clock) (index : Nat) (connection : Connection) (result : SqlRun α),
      program.hasOneBranch clock index connection = true →
        (program.Branch clock index connection result ↔ result = program.runFrom clock index connection) := by
  induction program with
  | pure value =>
    intro clock index connection result _
    rw [Sql.branch_pure_iff]
    rfl
  | exec statement values rest later =>
    intro clock index connection result one
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason =>
      rw [Sql.branch_stopped_iff step]
      simp [Sql.runFrom, step]
    | continued output next others =>
      simp only [Sql.hasOneBranch, step, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at one
      obtain ⟨⟨rfl, notChoice⟩, restOne⟩ := one
      constructor
      · intro branch
        obtain ⟨x, tail, allowed, laterBranch, rfl⟩ := (Sql.branch_continued_iff step _ rfl).mp branch
        have sample := sample_only notChoice allowed
        rw [sample] at restOne
        rw [(later x clock (index + 1) next tail restOne).mp laterBranch]
        simp only [Sql.runFrom, step, sample]
      · rintro rfl
        exact Sql.Branch.actual _ _ _ _

/-- A certified single branch permits precisely the sampled semantic record.
Proof sketch: recover the host branch and use its uniqueness. -/
theorem Sql.executions_one {α : Type} {p : Sql α} {s : Interaction.State}
    (one : p.hasOneBranch s.clock s.index s.connection = true) :
    p.executions s = fun u => p.record s (p.runFrom s.clock s.index s.connection) = u := by
  funext u
  apply propext
  constructor
  · intro h
    obtain ⟨r, branch, rfl⟩ := Sql.exists_branch h
    rw [(branch_iff_actual _ _ _ _ r one).mp branch]
  · rintro rfl
    exact Sql.Branch.executes (s := s) (Sql.Branch.actual _ _ _ _)

/-- Singleton executions are equivalent when their complete records agree.
Proof sketch: rewrite both execution predicates to singletons. -/
theorem Sql.EquivAt.of_one_branch {α : Type} {first second : Sql α} {state : ExecutionContext}
    (leftOne : first.hasOneBranch state.clock state.index state.connection = true)
    (rightOne : second.hasOneBranch state.clock state.index state.connection = true)
    (same : first.record state.state (first.runFrom state.clock state.index state.connection) =
      second.record state.state (second.runFrom state.clock state.index state.connection)) :
    first.EquivAt second state := by
  unfold EquivAt
  rw [executions_one (s := state.state) leftOne, executions_one (s := state.state) rightOne]
  exact congrArg (fun r => fun u => r = u) same

/-- Two programs that each have one branch at a context have equal views there when the projected
actual observations are equal. Proof sketch: each side realizes exactly its projected actual
observation, so the two realization conditions both say "equals that observation". -/
theorem Sql.View.EquivAt.of_one_branch {α : Type} {first second : Sql α}
    {left : Sql.View first} {right : Sql.View second} {state : ExecutionContext}
    (leftOne : first.hasOneBranch state.clock state.index state.connection = true)
    (rightOne : second.hasOneBranch state.clock state.index state.connection = true)
    (same : left.fullObservation state (first.runFrom state.clock state.index state.connection) =
      right.fullObservation state (second.runFrom state.clock state.index state.connection)) :
    left.EquivAt right state :=
  observationProfile_of_singletons (fun result => Sql.branch_iff_actual first _ _ _ result leftOne)
    (fun result => Sql.branch_iff_actual second _ _ _ result rightOne) same

/-- Two programs that each have one branch at two contexts agree under a relation when their actual
runs agree. The one branch of each program is its actual run, so the forward and the backward cover
follow from the actual agreement. Proof sketch: a branch of either side equals its actual run, which
the actual agreement matches with the actual run of the other side. -/
theorem Sql.ScopedAt.of_one_branch {α : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {left right : Sql α} {first second : ExecutionContext}
    (leftOne : left.hasOneBranch first.clock first.index first.connection = true)
    (rightOne : right.hasOneBranch second.clock second.index second.connection = true)
    (agree : RunsAgree related first second
      (left.runFrom first.clock first.index first.connection)
      (right.runFrom second.clock second.index second.connection)) :
    Sql.ScopedAt related left right first second :=
  ⟨fun one branch => ⟨_, Sql.Branch.actual right _ _ _, by
      rw [(Sql.branch_iff_actual left _ _ _ one leftOne).1 branch]; exact agree⟩,
    fun one branch => ⟨_, Sql.Branch.actual left _ _ _, by
      rw [(Sql.branch_iff_actual right _ _ _ one rightOne).1 branch]
      exact ⟨agree.1.symm, agree.2.1.symm, agree.2.2⟩⟩⟩

/-- For every program, every clock that gives one date at every index (or no clock), every pair of start
indices and every connection: the check {name}`Sql.hasOneBranch` gives the same answer at both indices.
Plain words: whether a program has one branch does not depend on the start index when the clock is
constant. Proof sketch: induction on the program. One step runs the same at both indices
({name}`runScriptStep_index`), so the output and the connection that the check reads are equal. -/
theorem Sql.hasOneBranch_index {α : Type} (program : Sql α) (clock : Option Clock)
    (constant : ∀ assignment ∈ clock, ∀ one other, assignment one = assignment other) :
    ∀ (first second : Nat) (connection : Connection),
      program.hasOneBranch clock first connection = program.hasOneBranch clock second connection := by
  induction program with
  | pure value => intro first second connection; rfl
  | exec statement values rest later =>
    intro first second connection
    have same := runScriptStep_index runContext clock first second connection statement values
      (fun assignment member => constant assignment member _ _)
    simp only [Sql.hasOneBranch, same]
    cases runScriptStep runContext clock second connection statement values with
    | ended reason => rfl
    | continued output next others =>
      dsimp only
      cases Reply.sample? output with
      | none => rfl
      | some x => simp only [later x (first + 1) (second + 1) next]

/-- Two programs that each have one branch at a context have equal weak views there when the projected
actual observations are equal. Proof sketch: each side realizes exactly its projected actual
observation, so the two realization conditions both say "equals that observation". -/
theorem Sql.View.ObservationEquivAt.of_one_branch {α : Type} {first second : Sql α}
    {left : Sql.View first} {right : Sql.View second} {state : ExecutionContext}
    (leftOne : first.hasOneBranch state.clock state.index state.connection = true)
    (rightOne : second.hasOneBranch state.clock state.index state.connection = true)
    (same : left.observation (first.runFrom state.clock state.index state.connection) =
      right.observation (second.runFrom state.clock state.index state.connection)) :
    left.ObservationEquivAt right state :=
  observationProfile_of_singletons (fun result => Sql.branch_iff_actual first _ _ _ result leftOne)
    (fun result => Sql.branch_iff_actual second _ _ _ result rightOne) same

/-- The left sample must match the right sample when the latter is the
only permitted branch. Proof sketch: specialize forward coverage and
identify its witness with the unique right branch. -/
theorem Sql.ScopedAt.samples {α : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {left right : Sql α} {first second : ExecutionContext}
    (agree : Sql.ScopedAt related left right first second)
    (one : right.hasOneBranch second.clock second.index second.connection = true) :
    RunsAgree related first second
      (left.runFrom first.clock first.index first.connection)
      (right.runFrom second.clock second.index second.connection) := by
  obtain ⟨r, branch, matchRun⟩ := agree.forward _ (Sql.Branch.actual left _ _ _)
  rwa [(Sql.branch_iff_actual _ _ _ _ _ one).mp branch] at matchRun

/-- If either side permits a single branch, differing samples witness a
difference in the projected sets. Proof sketch: match the opposite sample
on the singleton side and substitute its unique witness. -/
theorem Sql.profile_samples {α β : Type} {p q : Sql α} {s : ExecutionContext}
    {f g : SqlRun α → β}
    (same : observationProfile (p.Branch s.clock s.index s.connection) f =
      observationProfile (q.Branch s.clock s.index s.connection) g)
    (one : (p.hasOneBranch s.clock s.index s.connection ||
      q.hasOneBranch s.clock s.index s.connection) = true) :
    f (p.runFrom s.clock s.index s.connection) = g (q.runFrom s.clock s.index s.connection) := by
  rcases Bool.or_eq_true_iff.mp one with left | right
  · obtain ⟨r, branch, eq⟩ := (observationProfile_eq_iff.mp same _).mpr
      ⟨_, Sql.Branch.actual q _ _ _, rfl⟩
    rwa [(Sql.branch_iff_actual _ _ _ _ _ left).mp branch] at eq
  · obtain ⟨r, branch, eq⟩ := (observationProfile_eq_iff.mp same _).mp
      ⟨_, Sql.Branch.actual p _ _ _, rfl⟩
    rw [(Sql.branch_iff_actual _ _ _ _ _ right).mp branch] at eq
    exact eq.symm

/-- Full semantic equality permits the same sample comparison under a
singleton certificate. Proof sketch: first transfer the evidence predicate. -/
theorem Sql.EquivAt.samples {α : Type} {p q : Sql α} {s : ExecutionContext}
    (same : p.EquivAt q s)
    (one : (p.hasOneBranch s.clock s.index s.connection ||
      q.hasOneBranch s.clock s.index s.connection) = true) :
    p.runFrom s.clock s.index s.connection = q.runFrom s.clock s.index s.connection :=
  Sql.profile_samples (p := p) (q := q) (s := s) (f := id) (g := id) (by rw [same.branches]) one

end Belay.Sqlite
