module

public import Belay.Core.Effects.Exec
import all Belay.Core.Effects.Syntax
import all Belay.Core.Effects.Exec

public section

set_option doc.verso true

/-! A proof for two interpreters reduces to their handlers and sequencing laws. -/

namespace Belay.Core.Effects

variable {Op : Type → Type 1} {Scope : Type → Type → Type 1} {A B D : Type}

namespace Program

/-- For every program, {name}`bind` with {name}`ret` gives the original program.
Proof sketch: use the law for each continuation. Nested bodies are unchanged. -/
theorem bind_ret (p : Program Op Scope A) : p.bind ret = p := by
  induction p with
  | ret => rfl
  | call op k ih => simp [bind, ih]
  | «scoped» tag body k _ ih => simp [bind, ih]

/-- For every program and two continuations, applying {name}`bind` twice equals
binding once to the continuation that binds the first result to the second.
Proof sketch: bind only recurses on the outer continuations in both cases. -/
theorem bind_assoc (p : Program Op Scope A) (f : A → Program Op Scope B)
    (g : B → Program Op Scope D) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret => rfl
  | call op k ih => simp [bind, ih]
  | «scoped» tag body k _ ih => simp [bind, ih]

/-- The internal syntax satisfies the monad laws by induction on its outer instructions. -/
instance : LawfulMonad (Program Op Scope) := LawfulMonad.mk' _
  (id_map := fun p => bind_ret p)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

/-- For any handler into a lawful monad, program and continuation, applying
{name}`fold` to their {name}`bind` equals binding the folded program to the
fold of the continuation at each result.
Proof sketch: move the bind through each instruction by associativity and apply
induction to its continuation. -/
theorem fold_bind {M : Type → Type u} [Monad M] [LawfulMonad M] (h : Handler Op Scope M)
    (p : Program Op Scope A) (k : A → Program Op Scope B) :
    (p.bind k).fold h = (p.fold h >>= fun x => (k x).fold h) := by
  induction p with
  | ret => simp [bind, fold]
  | call op next ih => simp [bind, fold, ih]
  | «scoped» tag body next _ ih => simp [bind, fold, ih]

end Program

/-- For two monads, a {name}`Handler` in each and a relation at every result
type, require agreement on pure values and ordinary calls, preservation by
each scope and closure under sequencing with related continuations. -/
structure Simulation {M : Type → Type u} {N : Type → Type v} [Monad M] [Monad N]
    (l : Handler Op Scope M) (r : Handler Op Scope N)
    (rel : {X : Type} → M X → N X → Prop) : Prop where
  /-- For every type and value, its two pure computations are related. -/
  ret : ∀ {X : Type} (x : X), rel (pure x) (pure x)
  /-- For every reply type and operation, the two {name}`Handler.call` results are related. -/
  call : ∀ {X : Type} (op : Op X), rel (l.call op) (r.call op)
  /-- For every pair of types and scope tag, applying {name}`Handler.scope` to
  any related bodies gives related results. -/
  scope : ∀ {X Y : Type} (tag : Scope X Y) {a b}, rel a b → rel (l.scope tag a) (r.scope tag b)
  /-- For all input and output types, any related computations bound to
  continuations related at every input give related sequences. -/
  bind : ∀ {X Y : Type} {a : M X} {b : N X} {f : X → M Y} {g : X → N Y},
    rel a b → (∀ x, rel (f x) (g x)) → rel (a >>= f) (b >>= g)

/-- For every pair of monads and handlers satisfying {name}`Simulation` for
a relation, the two {name}`Program.fold` results are related for every program.
Proof sketch: use the sequencing obligation for each continuation and
the scope obligation on the induction hypothesis for the nested body. -/
theorem Simulation.fold {M : Type → Type u} {N : Type → Type v} [Monad M] [Monad N]
    {l : Handler Op Scope M} {r : Handler Op Scope N}
    {rel : {X : Type} → M X → N X → Prop} (sim : Simulation l r rel)
    (p : Program Op Scope A) : rel (p.fold l) (p.fold r) := by
  induction p with
  | ret a => exact sim.ret a
  | call op k ih => exact sim.bind (sim.call op) ih
  | «scoped» tag body k inner ih => exact sim.bind (sim.scope tag inner) ih

end Belay.Core.Effects

namespace Belay.Core.Effects

variable {M : Type → Type} [Monad M] [LawfulMonad M] {S F G : Type}

/-- Sequencing the stateful interpreter obeys the monad laws when its choice
policy does. Proof sketch: expand bind and reassociate the underlying binds.
Only a returned value runs the next computation. -/
instance : LawfulMonad (Machine M S F G) := LawfulMonad.mk' _
  (id_map := by
    intro X p
    funext s
    change (p s >>= Machine.resume (fun x => pure x)) = p s
    conv => rhs; rw [← bind_pure (x := p s)]
    apply congrArg (fun k => p s >>= k)
    funext r
    cases r with
    | ret a t => cases a <;> rfl
    | unsupported | diverged => rfl)
  (pure_bind := by
    intro X Y x k
    funext s
    change (pure (Outcome.ret (Except.ok x) s) >>= Machine.resume k) = k x s
    rw [pure_bind]
    rfl)
  (bind_assoc := by
    intro X Y Z p f g
    funext s
    change ((p s >>= Machine.resume f) >>= Machine.resume g) =
      (p s >>= Machine.resume (fun x => f x >>= g))
    rw [bind_assoc]
    apply congrArg (fun k => p s >>= k)
    funext r
    cases r with
    | ret a t => cases a <;> simp [Machine.resume] <;> rfl
    | unsupported | diverged => simp [Machine.resume])

end Belay.Core.Effects
