import Belay.Sqlite.Program.EnvironmentLaws
import Belay.Sqlite.Claims.FreshExecution

set_option doc.verso true

/-! Execution equivalence compares a program's actual run and every complete branch outcome.
It provides unrestricted and precondition-scoped relations with composition rules. -/

namespace Belay.Sqlite

/-- Two programs have the same actual run and exactly the same complete branch outcomes
at this context. Outcomes include return values, errors, stopping reasons, partial traces,
and every connection field. The context's existing trace is shared by both programs.
Use this primitive for a single starting state; it has no unrestricted bind rule. -/
def Sql.EquivAt {α : Type} (first second : Sql α) (state : ExecutionContext) : Prop :=
  observationProfile (first.runFrom state.clock state.index state.connection)
    (first.Branch state.clock state.index state.connection) id =
  observationProfile (second.runFrom state.clock state.index state.connection)
    (second.Branch state.clock state.index state.connection) id

/-- Complete execution equivalence at every context satisfying the supplied predicate.
Contexts outside that domain impose nothing; an empty domain makes this true.
Use it when a schema or connection precondition restricts a comparison. Composition
also needs that each returning prefix reaches the continuation's domain. -/
def Sql.EquivOn {α : Type} (pre : ExecutionContext → Prop) (first second : Sql α) : Prop :=
  ∀ state, pre state → first.EquivAt second state

/-- Complete execution equivalence at every shared clock, statement index and connection.
It retains actual execution and all branch outcomes, including failed alternatives.
Use this unrestricted relation for ordinary compositional equivalence. -/
def Sql.Equiv {α : Type} (first second : Sql α) : Prop :=
  ∀ state, first.EquivAt second state

/-- Every returning branch from a context satisfying the precondition reaches a context
satisfying the postcondition for its returned value. Stopped branches require nothing.
Unlike a total-correctness check, this premise permits unmodeled stops. Use it to state
the domain needed by a continuation in restricted equivalence. -/
def Sql.ReturnsIn {α : Type} (program : Sql α) (pre : ExecutionContext → Prop)
    (post : α → ExecutionContext → Prop) : Prop :=
  ∀ state, pre state → ∀ result, program.Branch state.clock state.index state.connection result →
    ∀ value, result.value = some value → post value (state.finish result)

/-- Every program is completely equivalent to itself at all contexts.
Proof sketch: apply fixed-context reflexivity at each context. -/
theorem Sql.Equiv.refl {α : Type} (program : Sql α) : program.Equiv program :=
  fun _ => rfl

/-- Unrestricted complete equivalence is symmetric.
Proof sketch: reverse the fixed-context relation at each context. -/
theorem Sql.Equiv.symm {α : Type} {first second : Sql α}
    (same : first.Equiv second) : second.Equiv first := fun state => (same state).symm

/-- Unrestricted complete equivalence is transitive for all three programs.
Proof sketch: compose the fixed-context relations at each context. -/
theorem Sql.Equiv.trans {α : Type} {first second third : Sql α}
    (one : first.Equiv second) (two : second.Equiv third) : first.Equiv third :=
  fun state => (one state).trans (two state)

/-- Ordinary SQL equivalence compares complete actual and branch executions. The
standard notation {lean}`(Sql.pure 1 : Sql Nat) ≈ Sql.pure 1` uses this relation. -/
instance sqlSetoid {α : Type} : Setoid (Sql α) where
  r := Sql.Equiv
  iseqv := ⟨Sql.Equiv.refl, Sql.Equiv.symm, Sql.Equiv.trans⟩

/-- At a fixed context, equivalent programs check exactly the same arbitrary
postconditions, including their treatment of SQL errors and unmodeled stops.
Proof sketch: replace each complete branch using the branch-set equivalence. -/
theorem Sql.EquivAt.check_iff {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) (post : α → ExecutionContext → Prop) :
    first.check post state ↔ second.check post state := by
  constructor
  · intro checked result branch
    exact checked result (((observationProfile_id_eq_iff.mp same).2 result).mpr branch)
  · intro checked result branch
    exact checked result (((observationProfile_id_eq_iff.mp same).2 result).mp branch)

/-- Every unrestricted comparison can be used on any chosen domain. No fact is
required outside that domain. Proof sketch: specialize the unrestricted relation. -/
theorem Sql.Equiv.on {α : Type} {first second : Sql α} (same : first.Equiv second)
    (pre : ExecutionContext → Prop) : Sql.EquivOn pre first second := fun state _ => same state

/-- Total-correctness checking implies the weaker condition on returning branches.
Proof sketch: specialize the check at each returned value; stopped branches impose nothing. -/
theorem Sql.returnsIn_of_check {α : Type} {program : Sql α} {pre : ExecutionContext → Prop}
    {post : α → ExecutionContext → Prop}
    (checked : ∀ state, pre state → program.check post state) : program.ReturnsIn pre post := by
  intro state entry result branch value returned
  simpa [returned] using checked state entry result branch

/-- Complete equivalence gives equal standard predicate transformers for all postconditions.
Proof sketch: extensionality reduces the claim to fixed-context branch checking. -/
theorem Sql.Equiv.transformer {α : Type} {first second : Sql α} (same : first ≈ second) :
    first.transformer = second.transformer := by
  ext post state
  exact (same state).check_iff (fun value state => (post.1 value state).down)

/-- At one shared context, equivalent programs satisfy the same total-success properties.
Proof sketch: total success is a check with a trace conjunction. -/
theorem Sql.EquivAt.andOk_iff {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) (post : α → ExecutionContext → Prop) :
    first.andOk post state ↔ second.andOk post state := same.check_iff _

/-- At one shared context, equivalent programs satisfy the same conditional properties.
Both reject unmodeled branches even when a non-OK prefix removes the final-property obligation.
Proof sketch: conditional success is a check with a trace implication. -/
theorem Sql.EquivAt.ifOk_iff {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) (post : α → ExecutionContext → Prop) :
    first.ifOk post state ↔ second.ifOk post state := same.check_iff _

/-- Completely equivalent programs have the same fresh triples for every database predicate
and initial-database-dependent postcondition. Proof sketch: specialize checking at each
fresh context; the valid database and complete environment quantifiers remain unchanged. -/
theorem Sql.Equiv.fresh_iff {α : Type} {first second : Sql α} (same : first ≈ second)
    (pre : Database → Prop) (post : Database → Env → α → ExecutionContext → Prop) :
    FreshTriple first pre post ↔ FreshTriple second pre post := by
  constructor
  · intro checked db entry env complete
    exact ((same _).check_iff _).mp (checked db entry env complete)
  · intro checked db entry env complete
    exact ((same _).check_iff _).mpr (checked db entry env complete)

/-- Complete equivalence transports universal S4 success for every database predicate.
Both sides quantify complete environments and retain raw and concrete branches.
Proof sketch: transport fresh error-free triples through their exact success bridge. -/
theorem Sql.Equiv.succeeds_iff {α : Type} {first second : Sql α} (same : first ≈ second)
    (pre : Database → Prop) : Succeeds first pre ↔ Succeeds second pre := by
  rw [← FreshTriple.succeeds_iff, ← FreshTriple.succeeds_iff]
  exact Sql.Equiv.fresh_iff same pre _

/-- Restricted equivalence composes when every returning prefix branch reaches the
continuation's comparison domain. Prefixes compare on the initial domain; continuations
compare on their value-dependent reached domains. Stopped prefixes skip both continuations
and require no reached-domain fact. Proof sketch: actual-run membership supplies the actual
continuation premise; the branch bind characterization splits every permitted outcome. -/
theorem Sql.EquivOn.bind {α β : Type} {first second : Sql α} {left right : α → Sql β}
    {pre : ExecutionContext → Prop} {post : α → ExecutionContext → Prop}
    (beforeSame : Sql.EquivOn pre first second)
    (tails : ∀ value, Sql.EquivOn (post value) (left value) (right value))
    (reaches : first.ReturnsIn pre post) :
    Sql.EquivOn pre (first.bind left) (second.bind right) := by
  intro state entry
  have same := beforeSame state entry
  apply observationProfile_id_eq_iff.mpr
  constructor
  · rw [Sql.runFrom_bind, Sql.runFrom_bind, ← (observationProfile_id_eq_iff.mp same).1]
    unfold SqlRun.andThen
    split
    · rfl
    · rename_i value returned
      have reached := reaches state entry _ (Sql.Branch.actual first _ _ _) value returned
      have following := (observationProfile_id_eq_iff.mp (tails value _ reached)).1
      dsimp only [ExecutionContext.finish] at following
      dsimp only
      rw [following]
  · intro result
    rw [Sql.branch_bind_iff, Sql.branch_bind_iff]
    constructor
    · rintro ⟨before, branch, later⟩
      refine ⟨before, ((observationProfile_id_eq_iff.mp same).2 before).mp branch, ?_⟩
      cases returned : before.value with
      | none => simpa [returned] using later
      | some value =>
        simp only [returned] at later ⊢
        obtain ⟨after, continuation, rfl⟩ := later
        have following := tails value _ (reaches state entry before branch value returned)
        exact ⟨after, ((observationProfile_id_eq_iff.mp following).2 after).mp continuation, rfl⟩
    · rintro ⟨before, branch, later⟩
      have original := ((observationProfile_id_eq_iff.mp same).2 before).mpr branch
      refine ⟨before, original, ?_⟩
      cases returned : before.value with
      | none => simpa [returned] using later
      | some value =>
        simp only [returned] at later ⊢
        obtain ⟨after, continuation, rfl⟩ := later
        have following := tails value _ (reaches state entry before original value returned)
        exact ⟨after, ((observationProfile_id_eq_iff.mp following).2 after).mpr continuation, rfl⟩

/-- Completely equivalent prefixes and pointwise completely equivalent continuations
give completely equivalent binds. Continuations may inspect their returned values.
Proof sketch: use the restricted rule with the domain that contains every context. -/
theorem Sql.Equiv.bind {α β : Type} {first second : Sql α} {left right : α → Sql β}
    (beforeSame : first ≈ second) (tails : ∀ value, left value ≈ right value) :
    first.bind left ≈ second.bind right := by
  have restricted := Sql.EquivOn.bind (Sql.Equiv.on beforeSame (fun _ => True))
    (fun value => Sql.Equiv.on (tails value) (fun _ => True)) (fun _ _ _ _ _ _ => True.intro)
  exact fun state => restricted state True.intro

/-- Replacing a completely equivalent prefix preserves bind with the same arbitrary
continuation. Proof sketch: the continuations are reflexively equivalent. -/
theorem Sql.Equiv.bind_right {α β : Type} {first second : Sql α}
    (same : first ≈ second) (next : α → Sql β) : first.bind next ≈ second.bind next :=
  Sql.Equiv.bind same (fun value => Sql.Equiv.refl (next value))

/-- Pointwise equivalent continuations may replace each other after any shared prefix.
Proof sketch: the prefix is reflexively equivalent and the bind rule retains reached contexts. -/
theorem Sql.Equiv.bind_left {α β : Type} (program : Sql α) {first second : α → Sql β}
    (same : ∀ value, first value ≈ second value) : program.bind first ≈ program.bind second :=
  Sql.Equiv.bind (Sql.Equiv.refl program) same

/-- Applying the same function to returned values preserves complete equivalence.
Stopped outcomes and all traces remain unchanged. Proof sketch: map is bind followed by pure. -/
theorem Sql.Equiv.map {α β : Type} {first second : Sql α} (same : first ≈ second)
    (function : α → β) : first.map function ≈ second.map function := by
  simpa only [Sql.bind_pure_map] using Sql.Equiv.bind_right same (fun value => Sql.pure (function value))

/-- Sending appended scripts respects complete equivalence of both sent parts.
The second part uses the first part's exact connection and next index; a stopped first
part skips it. Proof sketch: expand send-append, then use bind and map congruence. -/
theorem send_append_equiv {first second left right : Script}
    (beforeSame : send first ≈ send second) (suffix : send left ≈ send right) :
    send (first ++ left) ≈ send (second ++ right) := by
  rw [send_append, send_append]
  apply Sql.Equiv.bind beforeSame
  intro outputs
  change (send left).bind (fun after => .pure (outputs ++ after)) ≈
    (send right).bind (fun after => .pure (outputs ++ after))
  simpa only [Sql.bind_pure_map] using Sql.Equiv.map suffix (outputs ++ ·)

end Belay.Sqlite
