module

public import Belay.Core.Nondeterminism.Preconditions

public section

set_option doc.verso true

/-! Transfer guarantees through a change in state representation (ADR 0037 D12). -/

namespace Belay.Core

variable {C D : Type → Type 1} {S T E F G H A B O : Type}

/-- Two {name}`Run` records match when their event lists are equal and
both return equal replies in related states, both report unsupported
outcomes with arbitrary reasons, or both diverge. No other pair matches. -/
inductive Run.Matches (rel : S → T → Prop) : Run S E G A → Run T E H A → Prop where
  /-- Two returns share a trace and reply and have related final states. -/
  | ret {es a s t} : rel s t → Matches rel ⟨es, .ret a s⟩ ⟨es, .ret a t⟩
  /-- Both sides reach a gap after the same prefix. -/
  | gap {es g h} : Matches rel ⟨es, .unsupported g⟩ ⟨es, .unsupported h⟩
  /-- Both runs diverge after identical event lists. -/
  | diverged {es} : Matches rel ⟨es, .diverged⟩ ⟨es, .diverged⟩

/-- For all reply types, commands and related initial states, every
permitted concrete step has some abstract step satisfying {name}`Run.Matches`.
Unrelated states and records outside the concrete step relation impose no
condition. Other abstract steps need no concrete witness. -/
def StepSpec.Simulates (impl : StepSpec C S E G) (model : StepSpec C T E H)
    (rel : S → T → Prop) : Prop :=
  ∀ {X : Type} {s t} (cmd : C X) {r}, rel s t → impl.step s cmd r →
    ∃ u, model.step t cmd u ∧ Run.Matches rel r u

variable {impl : StepSpec C S E G} {model : StepSpec C T E H} {rel : S → T → Prop}

/-- Given {name}`StepSpec.Simulates`, for every host program and pair
of related initial states, every concrete {name}`Executes` record has an
abstract execution of that program satisfying {name}`Run.Matches`.
This includes unsupported and divergent runs. Unrelated inputs and
records outside the concrete execution relation impose no condition.
Proof sketch: induct on the concrete execution. A returning step matches
the reply used to select the continuation. A stop fixes the whole prefix. -/
theorem StepSpec.Simulates.run (sim : impl.Simulates model rel)
    {p : Program C A} {s t r} (init : rel s t) (exec : Executes impl p s r) :
    ∃ u, Executes model p t u ∧ Run.Matches rel r u := by
  induction exec generalizing t with
  | done => exact ⟨_, .done .., .ret init⟩
  | returned step _ ih =>
    obtain ⟨_, first, matchStep⟩ := sim _ init step
    cases matchStep with
    | ret next =>
      obtain ⟨_, rest, matchRest⟩ := ih next
      exact ⟨_, .returned first rest, by cases matchRest <;> constructor <;> assumption⟩
  | unsupported step =>
    obtain ⟨_, first, matchStep⟩ := sim _ init step
    cases matchStep
    exact ⟨_, .unsupported first, .gap⟩
  | diverged step =>
    obtain ⟨_, first, matchStep⟩ := sim _ init step
    cases matchStep
    exact ⟨_, .diverged first, .diverged⟩

/-- Given {name}`StepSpec.Simulates`, fix any program, divergence
policy and related inputs. Suppose that for every reply and trace, at
every related pair of final states, the abstract postcondition implies
the concrete one. Then abstract {name}`Program.pre` implies concrete
{name}`Program.pre`. Neither implication requires a conclusion when its
premise fails. There is no obligation for unrelated inputs or outputs.
Unsupported runs violate both policies. Only the liberal policy accepts divergence.
Proof sketch: use the matching execution and split on
its outcome. The two stop cases use exactly the same policy. -/
theorem StepSpec.Simulates.pre (sim : impl.Simulates model rel)
    {p : Program C A} {s t allow} {q : A → List E → S → Prop} {post : A → List E → T → Prop}
    (init : rel s t) (weaken : ∀ a es x y, rel x y → post a es y → q a es x)
    (valid : Program.pre model allow p post t) : Program.pre impl allow p q s := by
  apply Program.pre_iff.mpr
  intro r exec
  obtain ⟨u, hu, agreement⟩ := sim.run init exec
  have ok := Program.pre_iff.mp valid u hu
  cases agreement with
  | ret h => exact weaken _ _ _ _ h ok
  | gap | diverged => exact ok

namespace Program

variable {other : StepSpec D T F H} {p : Program C A} {q : Program D B}
  {left : Run S E G A → O} {right : Run T F H B → O}

/-- For every initial pair in the given relation and every run of the
first program under its specification, there is a run of the second under
its own specification whose right view equals the first run's left view.
Both views take entire {name}`Run` records, including stopped outcomes.
Unrelated inputs and records outside {name}`Executes` impose no condition. -/
def Refines (impl : StepSpec C S E G) (other : StepSpec D T F H)
    (p : Program C A) (q : Program D B) (initial : S → T → Prop)
    (left : Run S E G A → O) (right : Run T F H B → O) : Prop :=
  ∀ ⦃s t⦄, initial s t → ∀ ⦃r⦄, Executes impl p s r →
    ∃ u, Executes other q t u ∧ left r = right u

/-- Given {name}`StepSpec.Simulates`, if the concrete and abstract
views agree on every pair satisfying {name}`Run.Matches`, then for any
one program the concrete interpretation refines the abstract one under
those views on related inputs. No equality is required for unmatched
runs and {name}`Refines` imposes nothing on unrelated inputs.
Proof sketch: project the witness supplied by the simulation. -/
theorem refines_of_simulation (sim : impl.Simulates model rel)
    {view : Run T E H A → O} (agree : ∀ r u, Run.Matches rel r u → left r = view u) :
    Refines impl model p p rel left view := by
  intro _ _ init _ exec
  obtain ⟨u, hu, matched⟩ := sim.run init exec
  exact ⟨u, hu, agree _ _ matched⟩

/-- Given {name}`Refines` for two programs and their views, at any
related input pair, every property of observations that holds for the
right view of all second-program runs holds for the left view of all
first-program runs. Unrelated inputs and records outside the relevant
{name}`Executes` relation impose no condition.
Proof sketch: rewrite by the observation equality
for the witness of this concrete run. -/
theorem Refines.transfer (h : Refines impl other p q rel left right)
    {s t} (init : rel s t) (property : O → Prop)
    (all : ∀ u, Executes other q t u → property (right u)) :
    ∀ r, Executes impl p s r → property (left r) := by
  intro _ exec
  obtain ⟨u, hu, eq⟩ := h init exec
  rw [eq]
  exact all u hu

/-- For every state satisfying the initial predicate, require
{name}`pre` with the given policy and the postcondition applied to
that state. The remaining arguments are the reply, trace and final
state. An initial state outside the predicate imposes no condition. -/
def Hoare (spec : StepSpec C S E G) (allow : Bool) (initial : S → Prop)
    (p : Program C A) (post : S → A → List E → S → Prop) : Prop :=
  ∀ s, initial s → pre spec allow p (post s) s

/-- For any divergence policy, suppose the first program satisfies
{name}`Hoare` for the given initial predicate and intermediate condition.
For every admitted start, reply, prefix and intermediate state meeting
that condition, require {name}`pre` for the selected continuation from
that state. Its postcondition uses the original start and the prefix
appended to the front of the continuation trace. Then the bound program
satisfies the requested postcondition from every admitted start. Excluded
starts and failed intermediate premises impose no continuation obligation.
Proof sketch: use the bind law and weaken its first postcondition with
the second premise for each intermediate return. -/
theorem Hoare.bind {initial : S → Prop} {allow : Bool}
    {mid : S → A → List E → S → Prop} {post : S → B → List E → S → Prop}
    {k : A → Program C B} (first : Hoare impl allow initial p mid)
    (next : ∀ s a es t, initial s → mid s a es t →
      pre impl allow (k a) (fun b fs => post s b (es ++ fs)) t) :
    Hoare impl allow initial (p.bind k) post := by
  intro s init
  exact (pre_bind k _).mpr (consequence (fun a es t h => next s a es t init h) (first s init))

/-- For any state view and divergence policy, suppose the first
program and every continuation satisfy {name}`Hoare` from all states
with equality of the initial and final views, irrespective of replies
and traces. The bound program then satisfies the same condition from
all states. All premises and the conclusion use the same policy.
Proof sketch: use the intermediate state's view to chain the two equalities. -/
theorem Hoare.frame {allow : Bool} (view : S → O) {k : A → Program C B}
    (first : Hoare impl allow (fun _ => True) p (fun s _ _ t => view t = view s))
    (next : ∀ a, Hoare impl allow (fun _ => True) (k a) (fun s _ _ t => view t = view s)) :
    Hoare impl allow (fun _ => True) (p.bind k) (fun s _ _ t => view t = view s) := by
  apply first.bind
  intro s a es t _ eq
  exact consequence (fun _ _ _ h => Eq.trans h eq) (next a t trivial)

end Program
end Belay.Core
