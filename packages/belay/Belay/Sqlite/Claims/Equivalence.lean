import Belay.Sqlite.Claims.BranchRecords
import Belay.Sqlite.Program.EnvironmentLaws
import Belay.Sqlite.Claims.FreshExecution

set_option doc.verso true

namespace Belay.Sqlite
open Belay.Core Interaction

/-- Full semantic executions include the request trace and final state.
The raw descriptors that witness permission are not part of this comparison. -/
def Sql.executions {α : Type} (p : Sql α) (s : State) :=
  Executes (specification runContext) p.program s

/-- Equality of permitted core executions from a shared initial context. -/
def Sql.EquivAt {α : Type} (first second : Sql α) (state : ExecutionContext) : Prop :=
  first.executions state.state = second.executions state.state

/-- A semantic record retains exactly the host return value when there is one.
Proof sketch: split the host's optional return. -/
private theorem record_value {α : Type} (p : Sql α) (s : State) (r : SqlRun α) :
    (match (p.record s r).outcome with | .ret a _ => some a | _ => none) = r.value := by
  cases h : r.value <;> simp [Sql.record, h]

/-- Every branch witness can be reused by an equivalent host. Proof sketch:
recover a matching host path from the core execution, then replay each step
using the original evidence at the original successor. -/
theorem Sql.EquivAt.transfer {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) {r : SqlRun α}
    (h : first.Branch state.clock state.index state.connection r) :
    second.Branch state.clock state.index state.connection r := by
  have original : first.executions state.state (first.record state.state r) :=
    Sql.Branch.executes (s := state.state) h
  rw [show first.executions state.state = second.executions state.state from same] at original
  obtain ⟨t, other, eq⟩ := Sql.exists_branch original
  apply h.replay other (congrArg Belay.Core.Run.events eq.symm)
  rw [← record_value first state.state r, ← record_value second state.state t, eq]

/-- Equivalent programs have identical branch evidence. Proof sketch: transfer
each witness in both directions. The converse would lose request syntax. -/
theorem Sql.EquivAt.branches {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) :
    first.Branch state.clock state.index state.connection =
      second.Branch state.clock state.index state.connection :=
  funext fun _ => propext ⟨same.transfer, Sql.EquivAt.transfer (first := second)
    (second := first) (state := state) (Eq.symm same)⟩

/-- Complete execution equivalence at every context satisfying the supplied predicate.
Contexts outside that domain impose nothing; an empty domain makes this true.
Use it when a schema or connection precondition restricts a comparison. Composition
also needs that each returning prefix reaches the continuation's domain. -/
def Sql.EquivOn {α : Type} (pre : ExecutionContext → Prop) (first second : Sql α) : Prop :=
  ∀ state, pre state → first.EquivAt second state

/-- Complete execution equivalence at every shared clock, statement index and connection.
It retains every execution, including failed alternatives.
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

/-- Ordinary SQL equivalence compares complete semantic executions. The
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
    exact checked result (same.branches.symm ▸ branch)
  · intro checked result branch
    exact checked result (same.transfer branch)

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
Both sides quantify complete environments and retain all permitted branches.
Proof sketch: transport fresh error-free triples through their exact success bridge. -/
theorem Sql.Equiv.succeeds_iff {α : Type} {first second : Sql α} (same : first ≈ second)
    (pre : Database → Prop) : Succeeds first pre ↔ Succeeds second pre := by
  rw [← FreshTriple.succeeds_iff, ← FreshTriple.succeeds_iff]
  exact Sql.Equiv.fresh_iff same pre _

/-- Restricted equivalence composes when every returning prefix branch reaches the
continuation's comparison domain. Prefixes compare on the initial domain; continuations
compare on their value-dependent reached domains. Stopped prefixes skip both continuations
and require no reached-domain fact. Proof sketch: decompose a core bind. A returning prefix gives a host
witness establishing the continuation domain. The stopped cases need no tail. -/
theorem Sql.EquivOn.bind {α β : Type} {first second : Sql α} {left right : α → Sql β}
    {pre : ExecutionContext → Prop} {post : α → ExecutionContext → Prop}
    (beforeSame : Sql.EquivOn pre first second)
    (tails : ∀ value, Sql.EquivOn (post value) (left value) (right value))
    (reaches : first.ReturnsIn pre post) :
    Sql.EquivOn pre (first.bind left) (second.bind right) := by
  intro state entry
  have same := beforeSame state entry
  have next (es : List Event) (a : α) (t : State)
      (h : first.executions state.state ⟨es, .ret a t⟩) :
      (left a).executions t = (right a).executions t := by
    obtain ⟨r, branch, eq⟩ := Sql.exists_branch h
    cases value : r.value with
    | none => simp [record, value] at eq
    | some b =>
      simp [record, value] at eq
      obtain ⟨_, rfl, rfl⟩ := eq
      exact tails b _ (reaches state entry r branch b value)
  unfold EquivAt executions at *
  funext record
  apply propext
  rw [program_bind, program_bind, Executes.bind_iff, Executes.bind_iff, ← same]
  apply or_congr_left
  apply exists_congr
  intro es
  apply exists_congr
  intro a
  apply exists_congr
  intro t
  apply exists_congr
  intro u
  exact and_congr_right fun h => and_congr_left' (Iff.of_eq (congrFun (next es a t h) u))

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
