set_option doc.verso true

/-! Execute a program in a fixed world. The world supplies one typed answer per
question, so repeated reads agree. The execution laws cover results and gaps. -/

namespace BelayFoundations.Exec

/-- Describe a family of typed questions. For example, use {lean}`Bool`
for two switches. Use {lean}`Empty` if no program can ask a question. -/
structure Interface where
  /-- The identity of a question. Reusing the identity repeats the read. -/
  Q : Type
  /-- The type of a reply to each question. Use a constant family for uniform replies. -/
  A : Q → Type

/-- A well-founded computation. Use {name}`Pure.pure` to return a result without asking. -/
inductive Program (I : Interface) (α : Type) where
  /-- Finish with a modeled result. This can include a client error. -/
  | ret (a : α)
  /-- Stop where the model has no rule. Give a diagnostic reason. -/
  | gap (why : String)
  /-- Read one answer, then choose the continuation that uses it. -/
  | ask (q : I.Q) (k : I.A q → Program I α)

namespace Program
variable {I : Interface} {α β γ : Type}

/-- Continue after each modeled result. A gap bypasses the continuation. -/
def bind : Program I α → (α → Program I β) → Program I β
  | ret a, f => f a
  | gap reason, _ => gap reason
  | ask q k, f => ask q fun a => (k a).bind f

instance : Monad (Program I) where
  pure := ret
  bind := bind

/-- Return the answer itself. Use {name}`ask` to supply a continuation directly. -/
def query (q : I.Q) : Program I (I.A q) := ask q ret

/-- For every program, returning each result unchanged preserves the program.
Induct over the tree and compare continuations at each answer. -/
theorem bind_ret (p : Program I α) : p.bind ret = p := by
  induction p with
  | ret | gap => rfl
  | ask q k ih => simp only [bind]; congr; funext a; exact ih a

/-- For all programs and continuations, grouping two consecutive binds
does not change the tree. Induct over the first program. -/
theorem bind_assoc (p : Program I α) (f : α → Program I β) (g : β → Program I γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret | gap => rfl
  | ask q k ih => simp only [bind]; congr; funext a; exact ih a

instance : LawfulMonad (Program I) :=
  LawfulMonad.mk' _ (id_map := bind_ret) (pure_bind := fun _ _ => rfl)
    (bind_assoc := bind_assoc)
end Program

/-- Supply an answer to every question. For example, a constant world
can return the same time at every clock read. -/
abbrev World (I : Interface) := (q : I.Q) → I.A q

/-- The result of a run. Use the value case for a modeled rejection. -/
inductive End (α : Type) where
  /-- An ordinary program result. -/
  | value (a : α)
  /-- A reached part of the model with no semantics. -/
  | gap (why : String)
  deriving DecidableEq, Repr

variable {I : Interface} {α β : Type}

/-- Evaluate one path in a fixed world. Only reached questions are read. -/
def run (w : World I) : Program I α → End α
  | .ret a => .value a
  | .gap why => .gap why
  | .ask q k => run w (k (w q))

/-- In every world {name}`run` returns the supplied value immediately. -/
theorem run_ret (w : World I) (a : α) : run w (.ret a) = .value a := rfl

/-- In every world pure computations return their supplied value. -/
theorem run_pure (w : World I) (a : α) : run w (pure a : Program I α) = .value a := rfl

/-- A gap has the same reason in every world. -/
theorem run_gap (w : World I) (reason : String) :
    run w (.gap reason : Program I α) = .gap reason := rfl

/-- For every question and continuation, evaluate the continuation at the
world's answer in that same world. -/
theorem run_ask (w : World I) (q : I.Q) (k : I.A q → Program I α) :
    run w (.ask q k) = run w (k (w q)) := rfl

/-- A direct {name}`Program.query` always returns the world's answer. -/
theorem run_query (w : World I) (q : I.Q) :
    @run I (no_index (I.A q)) w (Program.query q) = .value (w q) := rfl

/-- In every world, {name}`Program.bind` continues on a value and preserves a gap.
Induct on the first tree. At a question use the hypothesis for the actual answer. -/
theorem run_bind (w : World I) (p : Program I α) (f : α → Program I β) :
    run w (p.bind f) = match run w p with
      | .value a => run w (f a)
      | .gap g => .gap g := by
  induction p with
  | ret | gap => rfl
  | ask q k ih => exact ih _

/-- Worlds that answer every question alike give the same result for every program.
Function extensionality makes the two worlds equal. -/
theorem run_congr {u v : World I} (h : ∀ q, u q = v q) (p : Program I α) :
    run u p = run v p := by rw [show u = v from funext h]

end BelayFoundations.Exec
