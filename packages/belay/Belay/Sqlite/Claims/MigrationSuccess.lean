import Belay.Sqlite.Claims.Migration

set_option doc.verso true

namespace Belay.Sqlite
open Belay.Sqlite Model

/-- Success from the supplied execution inputs means every raw or concrete branch
returns and has an error-free new trace. Earlier trace errors impose no condition.
Proof sketch: apply the existing success/check bridge at an empty observation prefix. -/
theorem Sql.succeedsFrom_iff_branches {α : Type} (program : Sql α)
    (clock : Option Clock) (index : Nat) (connection : Connection) :
    program.SucceedsFrom clock index connection ↔
      ∀ result, program.Branch clock index connection result →
        result.value.isSome = true ∧ result.outputs.allOk = true := by
  let state : ExecutionContext := ⟨clock, index, connection, []⟩
  constructor
  · intro success result branch
    have checked := (program.check_allOk_iff state).mpr ⟨rfl, success⟩
    have holds := checked result branch
    cases returned : result.value with
    | none => simp [returned] at holds
    | some value =>
      refine ⟨rfl, ?_⟩
      simpa only [returned, state, ExecutionContext.finish, List.nil_append] using holds
  · intro success
    apply ((program.check_allOk_iff state).mp ?_).2
    intro result branch
    obtain ⟨returned, ok⟩ := success result branch
    cases value : result.value with
    | none => simp [value] at returned
    | some value => simpa only [value, state, ExecutionContext.finish, List.nil_append] using ok

/-- A bind succeeds exactly when its prefix succeeds and every returning prefix branch
has a successful continuation at its raw reached connection and index. The starting
trace is irrelevant to success. Proof sketch: split all bind branches; an actual tail
branch detects prefix errors, and concatenated error-free traces give both directions. -/
theorem Sql.succeedsFrom_bind_iff {α β : Type} (program : Sql α) (next : α → Sql β)
    (clock : Option Clock) (index : Nat) (connection : Connection) :
    (program.bind next).SucceedsFrom clock index connection ↔
      program.SucceedsFrom clock index connection ∧
        ∀ first, program.Branch clock index connection first → ∀ value,
          first.value = some value →
            (next value).SucceedsFrom clock (index + first.outputs.length) first.connection := by
  simp only [Sql.succeedsFrom_iff_branches]
  constructor
  · intro success
    have beforeRun (first : SqlRun α) (branch : program.Branch clock index connection first) : first.value.isSome = true ∧ first.outputs.allOk = true := by
      cases returned : first.value with
      | none =>
        have impossible := (success _ (branch.bind_stopped returned next)).1
        simp at impossible
      | some value =>
        have whole := success _ (branch.bind_return returned next (Sql.Branch.actual (next value) _ _ _))
        have ok : first.outputs.allOk = true ∧
            ((next value).runFrom clock (index + first.outputs.length) first.connection).outputs.allOk = true := by
          simpa only [List.allOk, List.all_append, Bool.and_eq_true] using whole.2
        exact ⟨rfl, ok.1⟩
    refine ⟨beforeRun, ?_⟩
    intro first branch value returned last later
    have whole := success _ (branch.bind_return returned next later)
    exact ⟨whole.1, (by simpa only [List.allOk, List.all_append, Bool.and_eq_true] using whole.2 :
      first.outputs.allOk = true ∧ last.outputs.allOk = true).2⟩
  · rintro ⟨beforeRun, tails⟩ result branch
    obtain ⟨first, before, continuation⟩ := (Sql.branch_bind_iff program next _ _ _ result).mp branch
    obtain ⟨returned, ok⟩ := beforeRun first before
    cases returnedValue : first.value with
    | none => simp [returnedValue] at returned
    | some value =>
      simp only [returnedValue] at continuation
      obtain ⟨last, later, rfl⟩ := continuation
      have tail := tails first before value returnedValue last later
      exact ⟨tail.1, by simpa [List.allOk, List.all_append] using And.intro ok tail.2⟩

/-- Quiet projection of a branch with an error-free trace is empty. The branch premise
ensures the trace belongs to this program; arbitrary unmatched trace suffixes are not
silently discarded. Proof sketch: branch induction removes each successful selected step. -/
theorem Sql.View.project_quiet_of_allOk {α : Type} {program : Sql α} {clock index connection result}
    (branch : program.Branch clock index connection result) (ok : result.outputs.allOk = true) :
    (quiet program).project result.outputs = [] := by
  induction branch with
  | pure => rfl
  | stopped => simp [List.allOk, Output.endsRun] at ok
  | @continued statement values rest clock index connection actual next others found selected result step member choice later hypothesis =>
    have parts : selected.isError = false ∧ selected.endsRun = false ∧ result.outputs.allOk = true := by
      simpa [List.allOk, Bool.and_eq_true, and_assoc] using ok
    simp only [quiet, uniform, project, parts.1, parts.2.1, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    exact hypothesis parts.2.2

end Belay.Sqlite

/-! The observations of an application that runs after a successful quiet migration (ADR 0017, S6).
The observations of the application after the migration are the observations of the application alone, run
at the connection that a branch of the migration reaches and at the raw index shifted by the outputs of that
branch. Different branches can reach different connections: the actual observation uses the actual run, and
the set of branch observations is the union over the branches of the migration. -/

namespace Belay.Sqlite.Migration
open Model

/-- For a returning prefix branch with an error-free trace, the annotated observation of the migration
followed by any application branch is the observation of that application branch alone. The quiet
migration segment contributes no output. Proof sketch: split the projection at the prefix
({name}`Sql.View.project_bind_return`), then use {name}`Sql.View.project_quiet_of_allOk` and the
identity projection. -/
theorem afterView_observation_of_branch {μ α : Type} (migration : Sql μ) (replacement : Sql α)
    {clock : Option Clock} {index : Nat} {connection : Connection} {first : SqlRun μ} {value : μ}
    (before : migration.Branch clock index connection first) (returned : first.value = some value)
    (ok : List.allOk first.outputs = true) (last : SqlRun α) :
    (afterView migration replacement).observation { last with outputs := first.outputs ++ last.outputs } =
      last.observation := by
  have projected : (afterView migration replacement).project (first.outputs ++ last.outputs) = last.outputs := by
    have split := Sql.View.project_bind_return before (Sql.View.quiet migration) returned (fun _ => replacement)
      (fun _ => Sql.View.identity replacement) last.outputs
    have quiet := Sql.View.project_quiet_of_allOk before ok
    simp only [quiet, Sql.View.project_identity, List.nil_append] at split
    exact split
  change (last.value, (afterView migration replacement).project (first.outputs ++ last.outputs)) =
    (last.value, last.outputs)
  rw [projected]

/-- If the migration succeeds, then the actual observation of the migration followed by the replacement
equals the actual observation of the replacement alone, run at the connection that the actual run of the
migration reaches and at the raw index shifted by the outputs of that run. Proof sketch: the actual migration
run is a branch ({name}`Sql.Branch.actual`); {name}`Sql.runFrom_bind` splits the run, and
{name}`afterView_observation_of_branch` removes the quiet prefix. -/
theorem afterView_observation_actual {μ α : Type} (migration : Sql μ) (replacement : Sql α)
    (state : ExecutionContext) (success : migration.SucceedsFrom state.clock state.index state.connection) :
    (afterView migration replacement).observation
        ((after migration replacement).runFrom state.clock state.index state.connection) =
      (replacement.runFrom state.clock
        (state.index + (migration.runFrom state.clock state.index state.connection).outputs.length)
        (migration.runFrom state.clock state.index state.connection).connection).observation := by
  have actualBranch := Sql.Branch.actual migration state.clock state.index state.connection
  obtain ⟨returned, ok⟩ := (Sql.succeedsFrom_iff_branches migration _ _ _).mp success _ actualBranch
  obtain ⟨value, hasValue⟩ := Option.isSome_iff_exists.mp returned
  have run := Sql.runFrom_bind migration (fun _ => replacement) state.clock state.index state.connection
  change (afterView migration replacement).observation
    ((migration.bind fun _ => replacement).runFrom state.clock state.index state.connection) = _
  rw [run]
  unfold SqlRun.andThen
  simp only [hasValue]
  exact afterView_observation_of_branch migration replacement actualBranch hasValue ok _

/-- If the migration succeeds, then the set of observations of branches of the migration followed by the
replacement equals the union, over the branches of the migration, of the sets of observations of branches of
the replacement alone, run at the connection that the migration branch reaches and at the raw index shifted
by its outputs. This includes every raw and concrete branch of the migration, and the branches can reach
different connections. Proof sketch: split each bind branch with {name}`Sql.branch_bind_iff`; the success
premise gives the returned value and the quiet outputs of each migration branch, and
{name}`afterView_observation_of_branch` equates the observations. -/
theorem afterView_observation_branches {μ α : Type} (migration : Sql μ) (replacement : Sql α)
    (state : ExecutionContext) (success : migration.SucceedsFrom state.clock state.index state.connection)
    (observation : Option α × List Output) :
    (∃ result, (after migration replacement).Branch state.clock state.index state.connection result ∧
        (afterView migration replacement).observation result = observation) ↔
      ∃ first, migration.Branch state.clock state.index state.connection first ∧
        ∃ result, replacement.Branch state.clock (state.index + first.outputs.length) first.connection result ∧
          result.observation = observation := by
  constructor
  · rintro ⟨result, branch, seen⟩
    have bound : (migration.bind fun _ => replacement).Branch state.clock state.index state.connection result := branch
    obtain ⟨first, before, continuation⟩ := (Sql.branch_bind_iff migration _ _ _ _ result).mp bound
    obtain ⟨returned, ok⟩ := (Sql.succeedsFrom_iff_branches migration _ _ _).mp success first before
    obtain ⟨value, hasValue⟩ := Option.isSome_iff_exists.mp returned
    simp only [hasValue] at continuation
    obtain ⟨last, lastBranch, rfl⟩ := continuation
    exact ⟨first, before, last, lastBranch,
      (afterView_observation_of_branch migration replacement before hasValue ok last).symm.trans seen⟩
  · rintro ⟨first, before, last, lastBranch, seen⟩
    obtain ⟨returned, ok⟩ := (Sql.succeedsFrom_iff_branches migration _ _ _).mp success first before
    obtain ⟨value, hasValue⟩ := Option.isSome_iff_exists.mp returned
    exact ⟨_, Sql.Branch.bind_return before hasValue (fun _ => replacement) (last := last) lastBranch,
      (afterView_observation_of_branch migration replacement before hasValue ok last).trans seen⟩

/-- If the migration succeeds at the original context, then an original application translates into a
replacement after the migration whenever two facts hold. First, the actual observation of the original
application equals the actual observation of the replacement, run at the connection and shifted raw index
that the actual run of the migration reaches. Second, the original application has an observation exactly
when some branch of the migration is followed by a replacement branch, at the connection and shifted raw index
of that migration branch, with the same observation. The branches of the migration can reach different
connections. Proof sketch: identity projection leaves the original observations unchanged, and
{name}`afterView_observation_actual` and {name}`afterView_observation_branches` do the same for the
replacement after the migration. -/
theorem translatesAt_of_observations {μ α : Type} (migration : Sql μ) (original replacement : Sql α)
    (state : ExecutionContext) (success : migration.SucceedsFrom state.clock state.index state.connection)
    (actual : (original.runFrom state.clock state.index state.connection).observation =
      (replacement.runFrom state.clock
        (state.index + (migration.runFrom state.clock state.index state.connection).outputs.length)
        (migration.runFrom state.clock state.index state.connection).connection).observation)
    (branches : ∀ observation,
      (∃ result, original.Branch state.clock state.index state.connection result ∧
        result.observation = observation) ↔
      ∃ first, migration.Branch state.clock state.index state.connection first ∧
        ∃ result, replacement.Branch state.clock (state.index + first.outputs.length) first.connection result ∧
          result.observation = observation) :
    (Sql.View.identity original).ObservationEquivAt (afterView migration replacement) state := by
  apply observationProfile_eq_iff.mpr
  constructor
  · rw [afterView_observation_actual migration replacement state success, ← actual]
    simp [Sql.View.observation, Sql.View.project_identity, SqlRun.observation]
  · intro observation
    rw [afterView_observation_branches migration replacement state success, ← branches]
    simp [Sql.View.observation, Sql.View.project_identity, SqlRun.observation]

/-- A successful migration followed by a fixed pure application value has the same
weak observations as that pure value when only the migration segment is quiet.
Its connection and raw step count may differ. Proof sketch: every migration branch
returns with an empty quiet trace, and its pure continuation returns the fixed value. -/
theorem quiet_return_observation {μ α : Type} (migration : Sql μ) (value : α) (state : ExecutionContext)
    (success : migration.SucceedsFrom state.clock state.index state.connection) :
    ((Sql.View.quiet migration).bind (fun _ => .pure value) (fun _ => .pure value)).ObservationEquivAt
      (.pure value) state := by
  let view := (Sql.View.quiet migration).bind (fun _ => .pure value) (fun _ => .pure value)
  have constant result (branch : (migration.bind (fun _ => .pure value)).Branch
      state.clock state.index state.connection result) : view.observation result = (some value, []) := by
    obtain ⟨first, before, continuation⟩ := (Sql.branch_bind_iff migration (fun _ => .pure value) _ _ _ result).mp branch
    obtain ⟨returned, ok⟩ := (Sql.succeedsFrom_iff_branches _ _ _ _).mp success first before
    cases returnedValue : first.value with
    | none => simp [returnedValue] at returned
    | some resultValue =>
      simp only [returnedValue] at continuation
      obtain ⟨last, later, rfl⟩ := continuation
      have lastEq := (Sql.branch_pure_iff value _ _ _ last).mp later
      subst last
      apply Prod.ext
      · rfl
      · change ((Sql.View.quiet migration).bind (fun _ => .pure value) (fun _ => .pure value)).project
          (first.outputs ++ []) = []
        rw [Sql.View.project_bind_return before _ returnedValue]
        simp only [Sql.View.project, List.append_nil, Sql.View.project_quiet_of_allOk before ok]
  apply observationProfile_eq_iff.mpr
  constructor
  · exact constant _ (Sql.Branch.actual _ _ _ _)
  · intro seen
    constructor
    · rintro ⟨result, branch, equal⟩
      exact ⟨_, .pure value _ _ _, (constant result branch).symm.trans equal⟩
    · rintro ⟨result, branch, equal⟩
      have resultEq := (Sql.branch_pure_iff value _ _ _ result).mp branch
      subst result
      exact ⟨_, Sql.Branch.actual _ _ _ _, (constant _ (Sql.Branch.actual _ _ _ _)).trans equal⟩

/-- Running the application before a quiet migration preserves its weak observation
if the migration succeeds after every returning application branch at its exact raw
reached context. A stopped application still stops without running the migration.
This explicit sufficient premise does not change the pattern's original domain.
Proof sketch: replace each successful quiet tail by its remembered pure application
value, then use the program and view right-identity laws. -/
theorem before_observation {μ α : Type} (migration : Sql μ) (application : Sql α) (state : ExecutionContext)
    (success : ∀ result, application.Branch state.clock state.index state.connection result →
      ∀ value, result.value = some value →
        migration.SucceedsFrom state.clock (state.index + result.outputs.length) result.connection) :
    (beforeView application migration).ObservationEquivAt (Sql.View.identity application) state := by
  have compared := Sql.View.ObservationEquivOn.bind_same (Sql.View.identity application)
    (pre := fun context => context = state)
    (post := fun _ context => migration.SucceedsFrom context.clock context.index context.connection)
    (next := fun value => migration.bind fun _ => .pure value) (other := Sql.pure)
    (later := fun value => (Sql.View.quiet migration).bind (fun _ => .pure value) (fun _ => .pure value))
    (last := fun value => .pure value)
    (fun value context holds => quiet_return_observation migration value context holds)
    (by intro context equal result branch value returned; subst context; exact success result branch value returned)
  have identity := Sql.View.equiv_of_program_eq
    ((Sql.View.identity application).bind Sql.pure (fun value => .pure value))
    (Sql.View.identity application) ((Sql.bind_pure_map application id).trans (Sql.map_id application)) state
    (fun result _ => Sql.View.project_bind_pure _ result.outputs)
  exact (compared state rfl).trans identity.observation

end Belay.Sqlite.Migration
