module

public import Belay.Core.Effects.Semantics

public section

set_option doc.verso true

/-! Give the same program a concrete policy and a relational interpretation.
Allocate fresh requests before issuing them. Bind a shared answer once and
pass the value to its users. The environment is fixed for the entire fold. -/

namespace Belay.Core.Effects

variable {K : Type → Type 1} {S F G X : Type} {Scope : Type → Type → Type 1}

/-- Combine engine requests with the ordinary state and control instructions. -/
abbrev Operations (K : Type → Type 1) (S F G : Type) := Union (Request K) (Basic S F G)

/-- Ask one freshly allocated question. Bind its answer to share the value. -/
@[expose] def Request.ask (q : Request K X) : Program (Operations K S F G) Scope X :=
  .call (.left q) .ret

/-- Fixed external inputs. A missing input produces a gap only on demand. -/
structure Inputs (m : RequestSemantics K) (G : Type) where
  /-- Read a validated external answer, if available. -/
  read : {X : Type} → (q : Request K X) → Option {x // m.permits q.kind x}
  /-- Explain which required reading was missing. -/
  missing : RequestId → G

/-- Engine choices must be legal. A sampler has no authority over external inputs. -/
abbrev Policy (m : RequestSemantics K) :=
  {X : Type} → (q : Request K X) → m.origin q.kind = .engine → {x // m.permits q.kind x}

/-- A scope interpreter determines how to run each nested body. -/
abbrev Scopes (Scope : Type → Type → Type 1) (M : Type → Type) :=
  {X Y : Type} → Scope X Y → M X → M Y

namespace Inputs

variable {m : RequestSemantics K}

/-- A supplied value leaves the database unchanged. An absence stops the branch. -/
@[expose] def external (e : Inputs m G) (q : Request K X) (s : S) : Result S F G X :=
  match e.read q with
  | some x => .ret (.ok x.val) s
  | none => .unsupported (e.missing q.id)

/-- Run one request. Only engine choices consult the policy. -/
@[expose] def choose (e : Inputs m G) (pick : Policy m) (q : Request K X) :
    Machine Id S F G X := fun s =>
  if h : m.origin q.kind = .engine then .ret (.ok (pick q h).val) s
  else e.external q s

/-- For each engine answer in the given relation, pair that answer with the
unchanged state. An external question always has a single outcome. -/
@[expose] def interpret (e : Inputs m G) (answers : {A : Type} → Request K A → ND A)
    (q : Request K X) : Machine ND S F G X := fun s =>
  if m.origin q.kind = .engine then (fun x => Outcome.ret (.ok x) s) <$> answers q
  else pure (e.external q s)

/-- Run a program with a certified engine policy. Sample ordinary choices. -/
@[expose] def concrete (e : Inputs m G) (pick : Policy m) (scope : Scopes Scope (Machine Id S F G)) :
    Handler (Operations K S F G) Scope (Machine Id S F G) where
  call
    | .left q => e.choose pick q
    | .right op => Basic.handle (M := Id) (fun c => c.sample) op
  scope := scope

/-- Combine a relation on engine answers with the ordinary stateful semantics. -/
@[expose] def relational (e : Inputs m G) (scope : Scopes Scope (Machine ND S F G)) :
    Handler (Operations K S F G) Scope (Machine ND S F G) where
  call
    | .left q => e.interpret (fun r => m.permits r.kind) q
    | .right op => Basic.handle (M := ND) (fun c => c.permits) op
  scope := scope

/-- At every state, the relational interpretation contains the selected result
of each request. Proof sketch: use policy legality or the fixed external result. -/
theorem choose_allows (e : Inputs m G) (pick : Policy m) (q : Request K X) :
    Allows (S := S) (F := F) (e.choose pick q) (e.interpret (fun r => m.permits r.kind) q) := by
  intro s
  unfold choose interpret
  split
  · exact ⟨_, (pick q ‹_›).property, rfl⟩
  · exact rfl

/-- For all paired scope handlers preserving membership on related bodies,
every concrete run belongs to the relational fold, including exits and gaps.
Proof sketch: combine the request and basic laws by structural simulation. -/
theorem concrete_allows (e : Inputs m G) (pick : Policy m)
    (run : Scopes Scope (Machine Id S F G)) (spec : Scopes Scope (Machine ND S F G))
    (law : ∀ {A B} (tag : Scope A B) {a b}, Allows a b → Allows (run tag a) (spec tag b))
    (p : Program (Operations K S F G) Scope X) :
    Allows (p.fold (e.concrete pick run)) (p.fold (e.relational spec)) := by
  refine Simulation.fold (l := e.concrete pick run) (r := e.relational spec)
    (rel := fun a b => Allows a b)
    { ret := fun _ _ => rfl, call := ?_, scope := law, bind := Allows.bind } p
  intro A op
  cases op with
  | left q => exact e.choose_allows pick q
  | right op => exact basic_allows op

end Inputs

/-- Keep a compact residual object until a continuation requires a typed
answer. A specialized operation may instead consume the descriptor directly. -/
structure Residual (m : RequestSemantics K) (R : Type → Type u) where
  /-- Build a descriptor without enumerating its values. -/
  retain : {A : Type} → Request K A → R A
  /-- Interpret a descriptor as its possible answers. -/
  resolve : {A : Type} → R A → ND A
  /-- For each engine request the descriptor denotes all and only legal answers. -/
  exact : ∀ {A} (q : Request K A), m.origin q.kind = .engine →
    resolve (retain q) = m.permits q.kind

namespace Residual

variable {m : RequestSemantics K} {R : Type → Type u}

/-- Ordinary continuations receive concrete answers. The relation keeps
each answer paired with the effects of that continuation. -/
@[expose] def symbolic (r : Residual m R) (e : Inputs m G)
    (scope : Scopes Scope (Machine ND S F G)) :
    Handler (Operations K S F G) Scope (Machine ND S F G) where
  call
    | .left q => e.interpret (fun a => r.resolve (r.retain a)) q
    | .right op => Basic.handle (M := ND) (fun c => c.permits) op
  scope := scope

/-- Folding any program with exact residuals and ordinary continuations
gives exactly the relational outcomes for the same scopes and inputs.
Proof sketch: prove equality of call handlers by the descriptor law.
Identical handlers give identical folds for all programs. -/
theorem symbolic_exact (r : Residual m R) (e : Inputs m G)
    (scope : Scopes Scope (Machine ND S F G)) (p : Program (Operations K S F G) Scope X) :
    p.fold (r.symbolic e scope) = p.fold (e.relational scope) := by
  apply congrArg (fun h => p.fold h)
  unfold symbolic Inputs.relational
  congr 1
  funext A op
  cases op with
  | right => rfl
  | left q =>
    funext s
    simp only [Inputs.interpret]
    split
    · rw [r.exact q ‹_›]
    · rfl

end Residual
end Belay.Core.Effects
