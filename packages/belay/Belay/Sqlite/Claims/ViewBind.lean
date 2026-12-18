import Belay.Sqlite.Claims.ViewEquivalence

set_option doc.verso true

namespace Belay.Sqlite
open Model

/-- For every predicate of permitted results, a chosen output of a continuing step also
continues: a concrete alternative or a permitted result is rows.
Proof sketch: raw choices use the premise; concrete choices reduce to rows. -/
private theorem choice_continues {permits : Bags.Ranked (List Value) → Prop}
    {actual selected : Output}
    (choice : OutputChoice permits actual selected)
    (continued : actual.endsRun = false) : selected.endsRun = false := by
  rcases choice with rfl | concrete
  · exact continued
  · cases actual <;> simp only at concrete <;> obtain ⟨rows, _, rfl⟩ := concrete <;> rfl

/-- For every stopped prefix branch and continuation annotation, projecting the bound
program's prefix gives exactly the prefix's projection. The continuation contributes
nothing. Proof sketch: induction on the prefix branch stops at its unmodeled output. -/
theorem Sql.View.project_bind_stopped {α β : Type} {program : Sql α} {clock index connection first}
    (branch : program.Branch clock index connection first) (view : View program)
    (stopped : first.value = none) (next : α → Sql β) (later : ∀ value, View (next value)) :
    (view.bind next later).project first.outputs = view.project first.outputs := by
  induction branch with
  | pure => cases stopped
  | stopped => cases view; rfl
  | @continued statement values rest clock index connection actual state others found selected result step member choice _ hypothesis =>
    cases view with
    | exec hidden views =>
      have continued := choice_continues choice (runScriptStep_executions_continue step found member)
      simp only [bind, project, continued, Bool.false_eq_true, ↓reduceIte]
      rw [hypothesis (views selected) stopped]

/-- For every returning prefix branch, continuation annotation and suffix trace, projecting
their concatenation equals the prefix projection followed by that returned value's
continuation projection. The suffix can be any trace; when it is a continuation branch,
{name}`Sql.Branch.bind_return` supplies the combined execution branch. Proof sketch:
induction on the prefix branch follows its selected outputs and then its returned value. -/
theorem Sql.View.project_bind_return {α β : Type} {program : Sql α} {clock index connection first}
    (branch : program.Branch clock index connection first) (view : View program)
    {value : α} (returned : first.value = some value) (next : α → Sql β)
    (later : ∀ value, View (next value)) (suffix : List Output) :
    (view.bind next later).project (first.outputs ++ suffix) =
      view.project first.outputs ++ (later value).project suffix := by
  induction branch with
  | pure => cases returned; cases view; rfl
  | stopped => cases returned
  | @continued statement values rest clock index connection actual state others found selected result step member choice _ hypothesis =>
    cases view with
    | exec hidden views =>
      have continued := choice_continues choice (runScriptStep_executions_continue step found member)
      simp only [bind, List.cons_append, project, continued, Bool.false_eq_true, ↓reduceIte]
      rw [hypothesis (views selected) returned]
      split <;> rfl

/-- For a returning prefix branch, finishing the concatenated run through a bound view
equals finishing each segment through its own view. The continuation starts after every
raw prefix step, with the full prefix connection and projected prior observations. This
identity concerns observations; actual continuation execution uses the unchanged raw
context. Proof sketch: the trace concatenation law and associativity of raw step counts. -/
theorem Sql.View.finish_bind_return {α β : Type} {program : Sql α} (state : ExecutionContext)
    {first : SqlRun α} (branch : program.Branch state.clock state.index state.connection first)
    (view : View program) {value : α} (returned : first.value = some value)
    (next : α → Sql β) (later : ∀ value, View (next value)) (last : SqlRun β) :
    (view.bind next later).finish state { last with outputs := first.outputs ++ last.outputs } =
      (later value).finish (view.finish state first) last := by
  simp only [finish, ExecutionContext.finish, List.length_append]
  rw [project_bind_return branch view returned]
  simp [List.append_assoc, Nat.add_assoc]

/-- At one starting context, full observations agree exactly when the optional value,
projected trace, complete connection and raw step count agree. The count is independent
of the projected trace length. Proof sketch: extract the context fields, cancel the
shared starting index and trace, and reconstruct the observation. -/
theorem Sql.View.fullObservation_eq_iff {α : Type} {first second : Sql α}
    (left : View first) (right : View second) (state : ExecutionContext) (one two : SqlRun α) :
    left.fullObservation state one = right.fullObservation state two ↔
      left.observation one = right.observation two ∧ one.connection = two.connection ∧
        one.outputs.length = two.outputs.length := by
  constructor
  · intro same
    refine ⟨left.observation_eq_of_full right state one two same,
      congrArg (fun seen => seen.2.connection) same, ?_⟩
    exact Nat.add_left_cancel (congrArg (fun seen => seen.2.index) same)
  · rintro ⟨observed, connection, steps⟩
    have value := congrArg Prod.fst observed
    have outputs := congrArg Prod.snd observed
    change one.value = two.value at value
    change left.project one.outputs = right.project two.outputs at outputs
    simp only [fullObservation, finish, ExecutionContext.finish]
    rw [value, connection, steps, outputs]

/-- Replacing only the starting trace preserves full projected comparison. Execution
reads the unchanged clock, index and connection. This transports a proved comparison;
it does not transport an arbitrary trace-sensitive precondition. Proof sketch: cancel
the starting trace with the full-observation characterization for actual and branch results. -/
theorem Sql.View.EquivAt.with_outputs {α : Type} {first second : Sql α}
    {left : View first} {right : View second} {state : ExecutionContext}
    (same : left.EquivAt right state) (outputs : List Output) :
    left.EquivAt right { state with outputs } := by
  exact observationProfile_transport same (Sql.Branch.actual first _ _ _)
    (Sql.Branch.actual second _ _ _) (fun _ _ _ _ equal =>
      (fullObservation_eq_iff _ _ _ _ _).mpr ((fullObservation_eq_iff _ _ _ _ _).mp equal))

/-- Weak comparison lifts to full comparison if every pair of branches with the same
weak observation also has equal complete connections and raw step counts. These are
independent execution facts, not assumptions of the target comparison. Connection
equality includes counters, settings, transaction snapshots and the stored clock
assignment; the shared external clock is preserved automatically. Catalog resolution
and clock-sensitive execution must satisfy these same facts. Proof sketch: use the
weak correspondence to select each matching branch, then add its two frame facts.
Actual runs are branches, so the same premises cover actual equality separately. -/
theorem Sql.View.ObservationEquivAt.full_of_frames {α : Type} {first second : Sql α}
    {left : View first} {right : View second} {state : ExecutionContext}
    (same : left.ObservationEquivAt right state)
    (connections : ∀ one two, first.Branch state.clock state.index state.connection one →
      second.Branch state.clock state.index state.connection two →
      left.observation one = right.observation two → one.connection = two.connection)
    (steps : ∀ one two, first.Branch state.clock state.index state.connection one →
      second.Branch state.clock state.index state.connection two →
      left.observation one = right.observation two → one.outputs.length = two.outputs.length) :
    left.EquivAt right state := by
  exact observationProfile_transport same (Sql.Branch.actual first _ _ _)
    (Sql.Branch.actual second _ _ _) (fun one two before after observed =>
      (fullObservation_eq_iff left right state one two).mpr
        ⟨observed, connections one two before after observed, steps one two before after observed⟩)

/-- Equal weak tail observations concatenate equally after one fixed returning prefix.
The prefix remains the same execution branch and annotation. Proof sketch: apply the
projection concatenation law and keep the suffix's optional returned value. -/
theorem Sql.View.observation_bind_return_eq {α β : Type} {program : Sql α}
    (view : View program) {clock index connection first}
    (branch : program.Branch clock index connection first) {value : α} (returned : first.value = some value)
    (next other : α → Sql β) (later : ∀ value, View (next value)) (last : ∀ value, View (other value))
    (tail otherTail : SqlRun β) (same : (later value).observation tail = (last value).observation otherTail) :
    (view.bind next later).observation { tail with outputs := first.outputs ++ tail.outputs } =
      (view.bind other last).observation { otherTail with outputs := first.outputs ++ otherTail.outputs } := by
  dsimp only [observation]
  apply Prod.ext
  · have values := congrArg Prod.fst same
    exact values
  · change (view.bind next later).project (first.outputs ++ tail.outputs) =
      (view.bind other last).project (first.outputs ++ otherTail.outputs)
    rw [project_bind_return branch view returned, project_bind_return branch view returned]
    exact congrArg (view.project first.outputs ++ ·) (congrArg Prod.snd same)

/-- A branch after a shared raw prefix has a weakly matching branch when its returned
continuation compares at the prefix's exact raw context. Stopping prefixes match themselves.
Proof sketch: keep the prefix branch, match its tail and concatenate projected observations. -/
theorem Sql.View.observation_bind_branch {α β : Type} {program : Sql α}
    (view : View program) (state : ExecutionContext) (next other : α → Sql β)
    (later : ∀ value, View (next value)) (last : ∀ value, View (other value))
    (tails : ∀ beforeRun, program.Branch state.clock state.index state.connection beforeRun →
      ∀ value, beforeRun.value = some value → (later value).ObservationEquivAt (last value) (state.finish beforeRun))
    {result : SqlRun β} (branch : (program.bind next).Branch state.clock state.index state.connection result) :
    ∃ matched, (program.bind other).Branch state.clock state.index state.connection matched ∧
      (view.bind other last).observation matched = (view.bind next later).observation result := by
  obtain ⟨first, before, continuation⟩ := (Sql.branch_bind_iff program next _ _ _ result).mp branch
  cases returned : first.value with
  | none =>
    simp only [returned] at continuation
    subst result
    refine ⟨_, before.bind_stopped returned other, ?_⟩
    dsimp only [observation]
    apply Prod.ext
    · rfl
    · exact (project_bind_stopped before view returned other last).trans
        (project_bind_stopped before view returned next later).symm
  | some value =>
    simp only [returned] at continuation
    obtain ⟨tail, tailBranch, rfl⟩ := continuation
    obtain ⟨otherTail, otherBranch, equal⟩ := ((observationProfile_eq_iff.mp (tails first before value returned)).2 _).mp
      ⟨tail, tailBranch, rfl⟩
    exact ⟨_, before.bind_return returned other otherBranch,
      observation_bind_return_eq view before returned other next last later otherTail tail equal⟩

/-- After the same raw prefix and view, weakly equivalent continuations can replace
each other if every returning prefix branch reaches their raw comparison domain.
This rule does not replace a prefix using weak comparison. Proof sketch: preserve each
prefix branch and apply the continuation comparison at its exact reached inputs. -/
theorem Sql.View.ObservationEquivOn.bind_same {α β : Type} {program : Sql α}
    (view : View program) {next other : α → Sql β}
    {later : ∀ value, View (next value)} {last : ∀ value, View (other value)}
    {pre : ExecutionContext → Prop} {post : α → ExecutionContext → Prop}
    (tails : ∀ value, ObservationEquivOn (post value) (later value) (last value))
    (reaches : program.ReturnsIn pre post) :
    ObservationEquivOn pre (view.bind next later) (view.bind other last) := by
  intro state entry
  have forward beforeRun branch value returned := tails value _ (reaches state entry beforeRun branch value returned)
  apply observationProfile_eq_iff.mpr
  constructor
  · rw [Sql.runFrom_bind, Sql.runFrom_bind]
    let first := program.runFrom state.clock state.index state.connection
    have before : program.Branch state.clock state.index state.connection first := Sql.Branch.actual program _ _ _
    change (view.bind next later).observation (first.andThen _) =
      (view.bind other last).observation (first.andThen _)
    cases returned : first.value with
    | none =>
      simp only [SqlRun.andThen, returned]
      dsimp only [observation]
      apply Prod.ext
      · rfl
      · exact (project_bind_stopped before view returned next later).trans
          (project_bind_stopped before view returned other last).symm
    | some value =>
      simp only [SqlRun.andThen, returned]
      exact observation_bind_return_eq view before returned next other later last _ _
        (observationProfile_actual (forward first before value returned))
  · intro observed
    constructor
    · rintro ⟨result, branch, seen⟩
      obtain ⟨matched, permitted, equal⟩ := observation_bind_branch view state next other later last forward branch
      exact ⟨matched, permitted, equal.trans seen⟩
    · rintro ⟨result, branch, seen⟩
      obtain ⟨matched, permitted, equal⟩ := observation_bind_branch view state other next last later
        (fun beforeRun branch value returned => (forward beforeRun branch value returned).symm) branch
      exact ⟨matched, permitted, equal.trans seen⟩

/-- Matching full prefix observations give matching stopped bind observations.
Neither continuation runs. Proof sketch: projection stops with the prefix, and
its connection and raw step count are unchanged. -/
theorem Sql.View.full_bind_stopped_eq {α β : Type} {first second : Sql α}
    (left : View first) (right : View second) (state : ExecutionContext)
    {one two : SqlRun α} (before : first.Branch state.clock state.index state.connection one)
    (after : second.Branch state.clock state.index state.connection two)
    (same : left.fullObservation state one = right.fullObservation state two)
    (stopped : one.value = none) (otherStopped : two.value = none)
    (next other : α → Sql β) (later : ∀ value, View (next value)) (last : ∀ value, View (other value)) :
    (left.bind next later).fullObservation state { one with value := none } =
      (right.bind other last).fullObservation state { two with value := none } := by
  obtain ⟨observed, connection, steps⟩ := (fullObservation_eq_iff _ _ _ _ _).mp same
  apply (fullObservation_eq_iff _ _ _ _ _).mpr
  refine ⟨?_, connection, steps⟩
  dsimp only [observation]
  apply Prod.ext
  · rfl
  · exact (project_bind_stopped before left stopped next later).trans
      ((congrArg Prod.snd observed).trans (project_bind_stopped after right otherStopped other last).symm)

/-- Equal full prefix observations and equal full tail observations give equal full
bind observations. Tail comparison uses the first prefix's raw reached context;
its accumulated raw trace cancels before the projected prefixes are assembled.
Proof sketch: concatenate projections and raw lengths, retaining tail values and connections. -/
theorem Sql.View.full_bind_return_eq {α β : Type} {first second : Sql α}
    (left : View first) (right : View second) (state : ExecutionContext)
    {one two : SqlRun α} (before : first.Branch state.clock state.index state.connection one)
    (after : second.Branch state.clock state.index state.connection two)
    (same : left.fullObservation state one = right.fullObservation state two)
    {value : α} (returned : one.value = some value) (otherReturned : two.value = some value)
    (next other : α → Sql β) (later : ∀ value, View (next value)) (last : ∀ value, View (other value))
    (tail otherTail : SqlRun β)
    (tailSame : (later value).fullObservation (state.finish one) tail =
      (last value).fullObservation (state.finish one) otherTail) :
    (left.bind next later).fullObservation state { tail with outputs := one.outputs ++ tail.outputs } =
      (right.bind other last).fullObservation state { otherTail with outputs := two.outputs ++ otherTail.outputs } := by
  obtain ⟨beforeRun, _, counts⟩ := (fullObservation_eq_iff _ _ _ _ _).mp same
  obtain ⟨suffix, connection, steps⟩ := (fullObservation_eq_iff _ _ _ _ _).mp tailSame
  apply (fullObservation_eq_iff _ _ _ _ _).mpr
  refine ⟨?_, connection, by simp only [List.length_append, counts, steps]⟩
  dsimp only [observation]
  apply Prod.ext
  · have values := congrArg Prod.fst suffix
    exact values
  · change (left.bind next later).project (one.outputs ++ tail.outputs) =
      (right.bind other last).project (two.outputs ++ otherTail.outputs)
    rw [project_bind_return before left returned, project_bind_return after right otherReturned]
    have beforeOutputs := congrArg Prod.snd beforeRun
    have afterOutputs := congrArg Prod.snd suffix
    change left.project one.outputs = right.project two.outputs at beforeOutputs
    change (later value).project tail.outputs = (last value).project otherTail.outputs at afterOutputs
    rw [beforeOutputs, afterOutputs]

/-- One full bind branch has a corresponding branch when prefixes compare fully and
all returning left prefixes admit the tail comparison at their exact raw reached context.
Stopped prefixes require no tail premise. Proof sketch: split the branch, match its prefix,
then match its tail at equal execution inputs and concatenate both observations. -/
theorem Sql.View.EquivAt.bind_branch {α β : Type} {first second : Sql α}
    {left : View first} {right : View second} {state : ExecutionContext}
    (same : left.EquivAt right state) (next other : α → Sql β)
    (later : ∀ value, View (next value)) (last : ∀ value, View (other value))
    (tails : ∀ beforeRun, first.Branch state.clock state.index state.connection beforeRun →
      ∀ value, beforeRun.value = some value → (later value).EquivAt (last value) (state.finish beforeRun))
    {result : SqlRun β} (branch : (first.bind next).Branch state.clock state.index state.connection result) :
    ∃ matched, (second.bind other).Branch state.clock state.index state.connection matched ∧
      (right.bind other last).fullObservation state matched = (left.bind next later).fullObservation state result := by
  obtain ⟨one, before, continuation⟩ := (Sql.branch_bind_iff first next _ _ _ result).mp branch
  obtain ⟨two, after, prefixSame⟩ := ((observationProfile_eq_iff.mp same).2 _).mp ⟨one, before, rfl⟩
  have values := congrArg Prod.fst prefixSame
  obtain ⟨_, connections, steps⟩ := (fullObservation_eq_iff _ _ _ _ _).mp prefixSame
  cases returned : one.value with
  | none =>
    simp only [returned] at continuation
    subst result
    have stopped : two.value = none := values.trans returned
    exact ⟨_, after.bind_stopped stopped other,
      full_bind_stopped_eq right left state after before prefixSame stopped returned other next last later⟩
  | some value =>
    simp only [returned] at continuation
    obtain ⟨tail, tailBranch, rfl⟩ := continuation
    obtain ⟨otherTail, otherBranch, tailSame⟩ := ((observationProfile_eq_iff.mp (tails one before value returned)).2 _).mp
      ⟨tail, tailBranch, rfl⟩
    have otherReturned : two.value = some value := values.trans returned
    refine ⟨{ otherTail with outputs := two.outputs ++ otherTail.outputs },
      after.bind_return otherReturned other (last := otherTail) ?_, ?_⟩
    · simpa only [ExecutionContext.finish, connections, steps] using otherBranch
    · exact (full_bind_return_eq left right state before after prefixSame.symm returned otherReturned
        next other later last tail otherTail tailSame.symm).symm

end Belay.Sqlite
