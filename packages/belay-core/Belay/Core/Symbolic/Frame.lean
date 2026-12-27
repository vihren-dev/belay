module

public import Belay.Core.Nondeterminism

public section

set_option doc.verso true

/-! Local execution preserves the reply, trace and change together.
Representatives can share work only when their extracted inputs agree. -/

namespace Belay.Core.Symbolic

variable {S I D A B E G : Type}

/-- For every agreement relation and reading, each pair of states that
agree must give equal readings. Pairs that do not agree impose no
condition. The reading can itself be a predicate, such as a set of
permitted answers in {name}`ND`. -/
@[expose] def Respects (agree : S → S → Prop) (read : S → A) : Prop :=
  ∀ ⦃s t⦄, agree s t → read s = read t

/-- For any agreement relation, reading and function on its results,
if the reading satisfies {name}`Respects`, then its {name}`Function.comp`
with that function satisfies the same requirement. Without that assumption
there is no conclusion. Proof sketch: apply congruence to the two equal readings. -/
theorem Respects.map {agree : S → S → Prop} {read : S → A}
    (h : Respects agree read) (f : A → B) : Respects agree (f ∘ read) :=
  fun _ _ same => congrArg f (h same)

/-- An operation reads an input and returns a change. For example, extract
one table and replace just that table in the caller's original database. -/
structure Frame (S I D : Type) where
  /-- All information needed to execute the operation. -/
  extract : S → I
  /-- Apply a change to the original state of this branch. -/
  rebuild : S → D → S

namespace Frame

variable {T J H K W : Type} {f : Frame S I D}

/-- Preserve events, replies and stops. Change only a returning successor.
A reply can carry a modeled failure with its own partially updated state. -/
@[expose] def mapState (replace : S → T) (r : Run S E G A) : Run T E G A :=
  ⟨r.events, match r.outcome with
    | .ret a s => .ret a (replace s)
    | .unsupported g => .unsupported g
    | .diverged => .diverged⟩

/-- For every frame, ordinary evaluator and local evaluator, the following
equality must hold at each state. The ordinary runs equal the local runs on
the input from {name}`Frame.extract` after mapping {name}`mapState` over them
with {name}`Frame.rebuild` at that original state. This also equates empty
result sets, traces, gaps and divergence. -/
@[expose] def Exact (f : Frame S I D) (run : S → ND (Run S E G A))
    (eval : I → ND (Run D E G A)) : Prop :=
  ∀ s, run s = mapState (f.rebuild s) <$> eval (f.extract s)

/-- Recover a local relation directly from the ordinary evaluator.
An input that never arises has no local results. -/
@[expose] def extractResults (extract : S → I) (read : S → ND A) (i : I) : ND A :=
  fun result => ∃ s, extract s = i ∧ read s result

/-- For every extraction, relational reading and state, assume the reading
satisfies {name}`Respects` for equality of extracted inputs. Then
{name}`extractResults` at the extracted input equals the reading at the
original state. Without this assumption there is no conclusion.
Proof sketch: transfer results from a matching state or choose the
original state itself. -/
theorem extract_exact {extract : S → I} {read : S → ND A}
    (law : Respects (fun s t => extract s = extract t) read) (s : S) :
    extractResults extract read (extract s) = read s := by
  apply ND.ext
  intro result
  constructor
  · rintro ⟨t, same, hit⟩
    rwa [← law same]
  · exact fun hit => ⟨s, rfl, hit⟩

/-- An operation with unchanged state can use the unit change. -/
@[expose] def readOnly (extract : S → I) : Frame S I Unit :=
  ⟨extract, fun s _ => s⟩

/-- For any extraction and relation of runs with a unit change, assume the
relation satisfies {name}`Respects` for equality of extracted inputs.
Then {name}`readOnly` satisfies {name}`Exact` between two evaluators.
The ordinary evaluator maps {name}`mapState` over the original runs,
replacing each returning unit change by the original state. The local
evaluator is {name}`extractResults` for the extraction and the relation.
Without the agreement assumption there is no conclusion.
Proof sketch: apply {name}`extract_exact` and restore the original state. -/
theorem readOnly_exact {extract : S → I} {read : S → ND (Run Unit E G A)}
    (law : Respects (fun s t => extract s = extract t) read) :
    (readOnly extract).Exact (fun s => mapState (fun _ => s) <$> read s)
      (extractResults extract read) := by
  intro s
  simp only [readOnly, extract_exact law]

/-- Read and replace the entire state when finer dependencies are unknown. -/
@[expose] def whole (S : Type) : Frame S S S := ⟨id, fun _ => id⟩

/-- For every ordinary evaluator, {name}`whole` satisfies {name}`Exact`
with that same evaluator as the local evaluator. Proof sketch: the
identity update preserves all three possible outcomes. -/
theorem whole_exact (run : S → ND (Run S E G A)) : (whole S).Exact run run := by
  intro s
  have eq : (mapState id : Run S E G A → Run S E G A) = id := by
    funext r
    obtain ⟨events, out⟩ := r
    cases out <;> rfl
  simp [whole, eq]

/-- Sequence one run with a continuation selected by its reply and change.
The merge function composes the two updates. A stopped branch retains its
trace without evaluating the continuation. -/
@[expose] def resume (next : A → D → ND (Run H E G B)) (merge : A → D → H → W)
    (r : Run D E G A) : ND (Run W E G B) :=
  match r.outcome with
  | .ret a d => (fun t => (mapState (merge a d) t).prepend r.events) <$> next a d
  | .unsupported g => pure ⟨r.events, .unsupported g⟩
  | .diverged => pure ⟨r.events, .diverged⟩

/-- Execute the ordinary continuation at the real intermediate state. -/
@[expose] def sequence (run : S → ND (Run S E G A)) (next : A → S → ND (Run S E G B))
    (s : S) : ND (Run S E G B) :=
  run s >>= resume next (fun _ _ => id)

/-- A combined frame must supply the first input, derive the next input
from the actual intermediate change and reply, and merge both writes.
Each reply can select a different second frame. -/
structure Composition (f : Frame S I D) (g : A → Frame S J H) (joint : Frame S K W) where
  /-- The portion required by the first operation. -/
  initial : K → I
  /-- Apply intermediate effects before reading the continuation's dependencies. -/
  after : K → A → D → J
  /-- A single change relative to the original system. -/
  merge : A → D → H → W
  /-- For every state, applying the initial projection to the joint
  {name}`Frame.extract` result equals the first frame's extraction at that state. -/
  first : ∀ s, initial (joint.extract s) = f.extract s
  /-- For every state, reply and first change, applying the second input
  function to the joint {name}`Frame.extract` result, reply and change
  equals the reply-selected frame's extraction after {name}`Frame.rebuild`
  applies the first change to the original state. -/
  second : ∀ s a d, after (joint.extract s) a d = (g a).extract (f.rebuild s d)
  /-- For every state, reply and pair of changes, joint {name}`Frame.rebuild`
  with the merge of that reply and both changes equals rebuilding first
  with the first frame and change, then with the reply-selected frame and
  second change. -/
  install : ∀ s a d h, joint.rebuild s (merge a d h) = (g a).rebuild (f.rebuild s d) h

variable {run : S → ND (Run S E G A)} {eval : I → ND (Run D E G A)}

/-- For any first frame, reply-indexed second frames, joint frame and
ordinary and local evaluators, assume {name}`Exact` for the first pair and
for the second pair at every reply. Given a {name}`Composition` of the
frames, the joint frame satisfies {name}`Exact` for {name}`sequence` of
the ordinary evaluators and the following local evaluator.
For every joint input, run the first local evaluator on the projection
from {name}`Composition.initial`. Bind its results with {name}`resume`,
using the reply-selected local evaluator on {name}`Composition.after`
of the joint input, reply and first change. Combine changes with
{name}`Composition.merge`. Without all the hypotheses there is no conclusion.
Proof sketch: split each first outcome. At a return, substitute the
intermediate extraction and compose updates. Both stops preserve the
original event prefix. -/
theorem Exact.bind {g : A → Frame S J H} {joint : Frame S K W}
    {next : A → S → ND (Run S E G B)} {later : A → J → ND (Run H E G B)}
    (left : f.Exact run eval) (right : ∀ a, (g a).Exact (next a) (later a))
    (c : Composition f g joint) :
    joint.Exact (sequence run next) (fun k =>
      eval (c.initial k) >>= resume (fun a d => later a (c.after k a d)) c.merge) := by
  intro s
  dsimp only
  rw [sequence, left, c.first, bind_map_left, map_bind]
  congr 1
  funext r
  obtain ⟨events, out⟩ := r
  cases out with
  | ret a d =>
    simp only [resume, mapState, right a (f.rebuild s d), c.second, Functor.map_map]
    congr 1
    funext t
    obtain ⟨es, outcome⟩ := t
    cases outcome <;> simp [Run.prepend, c.install]
  | unsupported | diverged => simp [resume, mapState]

/-- Recover a change from the ordinary successor of a representative.
Different local descriptions of the same installed change are allowed. -/
structure Readback (f : Frame S I D) where
  /-- Read the effect relative to the representative's pre-state. -/
  change : S → S → D
  /-- For every pair of states with equal {name}`Frame.extract` results
  and every change, apply {name}`Frame.rebuild` to the second state and
  the change. Recover a change from that state and its successor.
  Rebuilding the first state with this recovered change must equal
  rebuilding it with the original change. Unequal inputs impose no condition. -/
  restores : ∀ s t, f.extract s = f.extract t → ∀ d,
    f.rebuild s (change t (f.rebuild t d)) = f.rebuild s d

/-- Transplant an ordinary run from the representative to the actual alternative. -/
@[expose] def Readback.transfer (back : Readback f) (s t : S) (r : Run S E G A) : Run S E G A :=
  mapState (fun u => f.rebuild s (back.change t u)) r

/-- For every frame, evaluator pair, {name}`Readback` and two states,
assume {name}`Exact` and equal {name}`Frame.extract` results. Mapping
{name}`Readback.transfer` from the second state to the first over all
ordinary runs at the second gives exactly the ordinary runs at the first.
If either hypothesis fails, there is no conclusion.
Proof sketch: factor both ordinary runs through the common local relation.
The readback law restores every returning state. Stops have no update. -/
theorem Exact.transfer (h : f.Exact run eval) (back : Readback f) {s t : S}
    (same : f.extract s = f.extract t) :
    (back.transfer s t <$> run t) = run s := by
  rw [h t, h s, same, Functor.map_map]
  congr 1
  funext r
  obtain ⟨es, out⟩ := r
  cases out <;> simp [Readback.transfer, mapState, back.restores s t same]

/-- For every frame, input set and representative set, each state in the
input set must have some state in the representative set with an equal
{name}`Frame.extract` result. States outside the input set impose no
condition. The representative need not be an input. -/
@[expose] def Covers (f : Frame S I D) (inputs reps : ND S) : Prop :=
  ∀ s, inputs s → ∃ t, reps t ∧ f.extract s = f.extract t

/-- Evaluate representatives and restore each result only at alternatives
with the same extracted input. The original state supplies all other data. -/
@[expose] def Readback.lift (back : Readback f) (run : S → ND (Run S E G A))
    (inputs reps : ND S) : ND (Run S E G A) :=
  fun result => ∃ s, inputs s ∧ ∃ t, reps t ∧ f.extract s = f.extract t ∧
    (back.transfer s t <$> run t) result

/-- For any frame, evaluator pair, {name}`Readback`, inputs and representatives,
if {name}`Exact` holds, every run in {name}`Readback.lift` belongs to the
ordinary runs over the inputs. No coverage assumption is needed.
Without exactness there is no conclusion.
Proof sketch: select the original state and apply {name}`Exact.transfer`. -/
theorem Exact.lift_sound (h : f.Exact run eval) (back : Readback f) (inputs reps : ND S) :
    back.lift run inputs reps ≤ (inputs >>= run) := by
  rintro result ⟨s, member, t, _, same, hit⟩
  rw [h.transfer back same] at hit
  exact ⟨s, member, hit⟩

/-- For any frame, evaluator pair, {name}`Readback`, inputs and representatives,
assume {name}`Exact` and {name}`Covers`. Every ordinary run over the inputs
then belongs to {name}`Readback.lift`. If either assumption fails, there
is no conclusion. Proof sketch: choose a representative for each input
and use {name}`Exact.transfer` backwards. -/
theorem Exact.lift_covers (h : f.Exact run eval) (back : Readback f) {inputs reps : ND S}
    (cover : f.Covers inputs reps) : (inputs >>= run) ≤ back.lift run inputs reps := by
  rintro result ⟨s, member, hit⟩
  obtain ⟨t, rep, same⟩ := cover s member
  exact ⟨s, member, t, rep, same, by rwa [h.transfer back same]⟩

/-- For every frame, evaluator pair, {name}`Readback`, input set and
representative set, assume {name}`Exact` and {name}`Covers`. The runs
from {name}`Readback.lift` then equal the ordinary runs over the inputs,
including the empty input case. If either assumption fails, there is no
conclusion. Proof sketch: combine {name}`Exact.lift_sound` and
{name}`Exact.lift_covers` by {name}`ND.le_antisymm`. -/
theorem Exact.lift (h : f.Exact run eval) (back : Readback f) {inputs reps : ND S}
    (cover : f.Covers inputs reps) : back.lift run inputs reps = (inputs >>= run) :=
  ND.le_antisymm (h.lift_sound back inputs reps) (h.lift_covers back cover)

/-- For every evaluator and two sets of states, if the retained states
are a subset of the inputs, the runs over the retained states are a
subset of the runs over the inputs. Without this inclusion there is no
conclusion. Proof sketch: {name}`ND.bind_mono` lifts the subset inclusion
through the same evaluator on both sides. -/
theorem fallback_sound {inputs retained : ND S} (subset : retained ≤ inputs)
    (run : S → ND (Run S E G A)) : (retained >>= run) ≤ (inputs >>= run) :=
  ND.bind_mono subset (fun _ => ND.le_refl _)

/-- For every evaluator and two sets of states, assume the retained
states are a subset of the inputs and {name}`Covers` holds for {name}`whole`
with those inputs and retained representatives. Then the runs over both
sets are equal. If either condition fails, there is no conclusion.
Proof sketch: use {name}`fallback_sound` for one inclusion. Whole-system
coverage gives the reverse inclusion by equality. -/
theorem fallback_exact {inputs retained : ND S} (subset : retained ≤ inputs)
    (cover : (whole S).Covers inputs retained) (run : S → ND (Run S E G A)) :
    (retained >>= run) = (inputs >>= run) := by
  refine ND.le_antisymm (fallback_sound subset run) (ND.bind_mono ?_ (fun _ => ND.le_refl _))
  intro s member
  obtain ⟨t, rep, same⟩ := cover s member
  exact (show s = t from same).symm ▸ rep

end Frame
end Belay.Core.Symbolic
