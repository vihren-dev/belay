import BelayFoundations.MixedReplay
import BelayFoundations.Checkpoint
import BelayFoundations.Completion

set_option doc.verso true

/-! Check {name}`BelayFoundations.Exec.interpret` on a public switch and
a hidden worker selection. {name}`BelayFoundations.Exec.Spec.Refines`
requires every run to be permitted. {name}`BelayFoundations.Exec.Spec.Covers`
requires a witness for each permitted job result.

Use {name}`BelayFoundations.Exec.interpret_simulates` to check the cache
and {name}`BelayFoundations.Resumption.thread` to check that the worker
persists across a suspension. Check that
{name}`BelayFoundations.Completion.round_trip` recovers the job results
and {name}`BelayFoundations.Exec.Spec.replay_refines` keeps each live
replay outcome within the batch specification. -/

namespace FoundationTests.Mixed
open BelayFoundations Exec Resumption

/-- False requests the switch and true requests a worker. -/
abbrev Service : Interface := ⟨Bool, fun _ => Bool⟩
/-- Only the switch is visible in the public world. -/
abbrev Public : Interface := ⟨Unit, fun _ => Bool⟩

/-- Each public switch has a concrete assignment, for example worker zero. -/
def policy : Contract (World Service) (World Public) where
  environment w := fun _ => w false
  allowed _ := True
  valid _ := True
  sound _ _ := trivial
  inhabited := ⟨fun _ => false,trivial⟩
  extendsEnv u _ := ⟨fun _ => u (), trivial, rfl⟩

/-- Read the switch and select one worker for both halves of a job. -/
def job : Program Service (Bool × Bool × Bool) := do
  let enabled ← Program.query false
  let worker ← Program.query true
  pure (enabled,worker,worker)

/-- Preserve the switch and allow either worker. -/
def permit : (q : Service.Q) → Spec Public (Service.A q)
  | false => Spec.lift (Program.query ())
  | true => Spec.choose (fun _ => True)

/-- The direct path of every client is permitted, including any reached gap.
Choose the actual worker at every opaque request. -/
theorem sound {A : Type} (p : Program Service A) :
    Spec.Refines policy p (interpret (rules permit) p) := by
  intro w _
  apply run_allowed
  intro q
  cases q with
  | false => rfl
  | true => exact ⟨_,trivial,rfl⟩

/-- The possible triples have exactly the public switch and two copies of one
worker. Expand the two requests and keep the hidden witness across both uses. -/
theorem results (u : World Public) (o : End (Bool × Bool × Bool)) :
    interpret (rules permit) job u o ↔ ∃ b : Bool, .value (u (),b,b) = o := by
  change Spec.bind (permit false) (fun x =>
    Spec.bind (permit true) (fun b => Spec.lift (.ret (x,b,b)))) u o ↔ _
  simp [permit, Spec.bind, Spec.choose, Spec.lift, Program.query, run]

/-- Every permitted job end has a concrete witness at that public switch.
Construct a world with the hidden worker from {name}`results`. -/
theorem coverage : Spec.Covers policy job (interpret (rules permit) job) := by
  intro u _ o h
  obtain ⟨b,rfl⟩ := (results u o).mp h
  exact ⟨fun q => if q then b else u (), trivial, rfl, rfl⟩

/-- Empty specifications cannot certify even a trivial universal property. -/
theorem empty (u : World Public) :
    ¬ Spec.Must (Spec.choose (fun _ : Bool => False)) u (fun _ => True) := by
  rintro ⟨⟨_, a, impossible, _⟩, _⟩
  exact impossible

/-- A one-bit service that commits to a worker and caches its choice. -/
def worker (_ : Service.Q) : StateT (Option Bool) (Program Service) Bool
  | none => .ask true fun b => .ret (b,some b)
  | some b => .ret (b,some b)

/-- A second call must agree with the first, even after a suspension. -/
def sticky (_ : Service.Q) : StateT (Option Bool) (Spec Public) Bool
  | none => Spec.choose fun x => x.2 = some x.1
  | some b => Spec.lift (.ret (b,some b))

/-- The worker implements the cache contract for every program and start.
Check one request for empty and populated caches, then apply state simulation. -/
theorem cache {A : Type} (p : Program Service A) :
    Simulates policy Eq (interpret (stateImpl worker) p) (interpret (stateRules sticky) p) := by
  apply interpret_simulates
  rintro q w _ t _ rfl
  cases t with
  | none => exact ⟨_,rfl,_,rfl,rfl⟩
  | some b => exact ⟨_,rfl,rfl⟩

/-- Emit one worker decision, then ask for the worker again at the next pull. -/
def two : Move Service Bool Bool Bool := fun resume => do
  let b ← Program.query true
  if resume then pure (.inl b) else pure (.inr (some b,true))

/-- Every concrete world emits and returns its worker. At the second pull
the cached worker is already present. Both facts reduce by execution. -/
theorem resume (w : World Service) :
    run w (drive (thread worker two) 1 (false,none)) =
      .value ([w true],.inr (true,some (w true))) ∧
    run w (drive (thread worker two) 2 (false,none)) =
      .value ([w true],.inl (w true,some (w true))) := ⟨rfl,rfl⟩

/-- Projecting complete local paths for this finite job recovers exactly its
public switch and two equal replies. Apply the finite round trip and {name}`results`. -/
theorem paths (u : World Public) (o : End (Bool × Bool × Bool)) :
    Completion.Outcome (Completion.Admitted
      (Completion.edge permit Completion.expose u) (.value (.inr job)) (fun _ => True)) o ↔
      ∃ b : Bool, End.value (u (),b,b) = o :=
  (Completion.round_trip permit u job o).trans (results u o)

/-- For the two-pull job the abstract cache permits exactly two matching
replies. Expand both state transitions. After the first choice, the second
reply must use the cached value. -/
theorem committed (u : World Public) (b c : Bool) :
    interpret (stateRules sticky) (drive two 2 false) none u
      (.value (([b],.inl c),some c)) ↔ b = c := by
  change Spec.bind (sticky true none) (fun x =>
    Spec.bind (sticky true x.2) (fun y =>
      Spec.lift (.ret (([x.1],(Sum.inl y.1 : Bool ⊕ Bool)),y.2)))) u _ ↔ _
  rw [show sticky true none = Spec.choose (I := Public)
    (fun x : Bool × Option Bool => x.2 = some x.1) from rfl, Spec.choose_bind]
  constructor
  · rintro ⟨⟨a,t⟩,eq,h⟩
    change t = some a at eq
    subst t
    simp [sticky, Spec.bind, Spec.lift, run] at h
    exact h.1.symm.trans h.2
  · rintro rfl
    exact ⟨(b,some b),rfl,_,rfl,rfl⟩

open Search Interactive

/-- An empty history allows the concrete world with both bits false. -/
theorem initial : Sat policy.valid [] := ⟨fun _ => false,trivial,by simp [Agrees]⟩

/-- Each new event records the worker unless the response is lost. -/
def event (lost prior : Bool) : Program Service (Option Bool) :=
  .ask true fun b => .ret (some (if lost then prior else b))

/-- For every finder, budget schedule and concrete world, every live end
represented after processing these events satisfies their mixed contract.
Combine {name}`sound` on the batch with {name}`Spec.replay_refines`. -/
theorem replay_ok (f : Finder policy.valid) (schedule : List (Bool × Nat))
    (w : World Service) (o : End (Option Bool)) (ho : live o)
    (seen : represents (replay f event (start (.ret (some false)) [] initial) schedule) w o) :
    interpret (rules permit) (Interactive.batch event (.ret (some false))
      (schedule.map Prod.fst)) (policy.environment w) o :=
  Spec.replay_refines f event schedule initial (sound _) w trivial o ho seen

end FoundationTests.Mixed
