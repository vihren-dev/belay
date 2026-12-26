import Belay.Sqlite.Claims.ViewEquivalenceBind

set_option doc.verso true

namespace Belay.Sqlite

/-- Identity views compare weakly exactly when the ordinary executions compare by
return value and trace. Proof sketch: identity projection leaves every trace unchanged. -/
theorem Sql.View.identity_observation_iff {α : Type} (first second : Sql α)
    (state : ExecutionContext) :
    (identity first).ObservationEquivAt (identity second) state ↔ first.ObservationEquivAt second state := by
  have identity_obs (program : Sql α) : (identity program).observation = SqlRun.observation := by
    funext result
    simp only [observation, projectReplies_identity, SqlRun.observation]
  simp only [ObservationEquivAt, Sql.ObservationEquivAt, identity_obs]

/-- Identity observations agree when values, replies, connections and raw step counts agree.
Proof sketch: identity preserves all replies. Descriptor evidence stays outside the observation. -/
theorem Sql.View.identity_full_eq_iff {α : Type} (first second : Sql α)
    (state : ExecutionContext) (one two : SqlRun α) :
    (identity first).fullObservation state one = (identity second).fullObservation state two ↔
      one.observation = two.observation ∧ one.connection = two.connection ∧
        one.outputs.length = two.outputs.length := by
  simp only [fullObservation_eq_iff, observation, projectReplies_identity, SqlRun.observation]

/-- Full execution equivalence implies identity-view comparison. The view omits
request syntax. Proof sketch: match each branch with the identical branch. -/
theorem Sql.View.identity_equiv_of_equiv {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) : (identity first).EquivAt (identity second) state := by
  have equal : (identity first).fullObservation state = (identity second).fullObservation state := by
    funext result
    simp only [fullObservation, finish_identity]
  simp only [EquivAt, equal, same.branches]

/-- Uniform annotation of a bind annotates its prefix and every returned continuation
uniformly. Proof sketch: structural induction follows every output continuation. -/
theorem Sql.View.uniform_bind {α β : Type} (hidden : Bool) (program : Sql α) (next : α → Sql β) :
    uniform hidden (program.bind next) = (uniform hidden program).bind next (fun value => uniform hidden (next value)) := by
  induction program with
  | pure => rfl
  | exec statement values rest hypothesis =>
    simp only [Sql.bind, uniform, bind]
    exact congrArg (Sql.View.exec hidden) (funext hypothesis)

/-- Binding a view to pure returns leaves its projected trace unchanged for every
recorded trace. Proof sketch: structural induction on the view and trace. -/
theorem Sql.View.project_bind_pure {α : Type} {program : Sql α} (view : View program) (replies : List Reply) :
    (view.bind Sql.pure (fun value => .pure value)).projectReplies replies = view.projectReplies replies := by
  induction view generalizing replies with
  | pure => rfl
  | exec hidden later hypothesis =>
    cases replies with
    | nil => rfl
    | cons output replies =>
      simp only [bind, projectReplies]
      rw [hypothesis output replies]

/-- Reassociating three annotated segments retains every projected trace, including
result-dependent continuations and unmatched suffixes. Proof sketch: structural
induction on the first annotation follows the same recorded replies. -/
theorem Sql.View.project_bind_assoc {α β γ : Type} {program : Sql α} (view : View program)
    (next : α → Sql β) (later : ∀ value, View (next value)) (last : β → Sql γ)
    (final : ∀ value, View (last value)) (replies : List Reply) :
    ((view.bind next later).bind last final).projectReplies replies =
      (view.bind (fun value => (next value).bind last) (fun value => (later value).bind last final)).projectReplies replies := by
  induction view generalizing replies with
  | pure => rfl
  | exec hidden views hypothesis =>
    cases replies with
    | nil => rfl
    | cons output replies =>
      simp only [bind, projectReplies]
      rw [hypothesis output replies]

/-- Views of equal programs compare fully if they project every permitted branch
trace equally. Actual execution is one of those branches. This explicitly supplies
the annotation correspondence that raw program equality alone cannot give.
Proof sketch: substitute the program equality, then match each identical raw result. -/
theorem Sql.View.equiv_of_program_eq {α : Type} {first second : Sql α}
    (left : View first) (right : View second) (programs : first = second) (state : ExecutionContext)
    (projections : ∀ result, first.Branch state.clock state.index state.connection result →
      left.projectReplies result.replies = right.projectReplies result.replies) : left.EquivAt right state := by
  subst second
  have observed result branch : left.fullObservation state result = right.fullObservation state result :=
    (fullObservation_eq_iff _ _ _ _ _).mpr ⟨Prod.ext rfl (projections result branch), rfl, rfl⟩
  apply observationProfile_eq_iff.mpr
  intro seen
  constructor
  · rintro ⟨result, branch, rfl⟩
    exact ⟨result, branch, (observed result branch).symm⟩
  · rintro ⟨result, branch, rfl⟩
    exact ⟨result, branch, observed result branch⟩

end Belay.Sqlite
