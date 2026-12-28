set_option doc.verso true

/-! Represent possible values at each assignment of shared inputs. Projection and
composition keep the assignment fixed so related observations stay correlated. -/

namespace BelayFoundations
namespace Indexed
variable {X A B : Type}

/-- Possible values under each assignment of the shared unknowns. -/
abbrev Family (X A : Type) := X → A → Prop

/-- View a determined value as a singleton at each index. -/
def graph (f : X → A) : Family X A := fun x a => a = f x

/-- Pair values under the same assignment. -/
def pair (r : Family X A) (s : Family X B) : Family X (A × B) :=
  fun x p => r x p.1 ∧ s x p.2

/-- For any two functions, pairing their graphs is the graph of their pointwise pair.
The two membership equations give equality of both coordinates. -/
theorem pair_graph (f : X → A) (g : X → B) :
    pair (graph f) (graph g) = graph (fun x => (f x, g x)) := by
  funext x p
  apply propext
  simp only [pair, graph, Prod.ext_iff]

/-- Compose through an intermediate value, keeping the index fixed. -/
def bind (r : Family X A) (k : A → Family X B) : Family X B :=
  fun x b => ∃ a, r x a ∧ k a x b

/-- Evidence can remove a candidate without introducing a new one. -/
def restrictTo (r : Family X A) (p : X → A → Prop) : Family X A :=
  fun x a => r x a ∧ p x a

/-- A partial function has at most one result at each index. -/
def Single (r : Family X A) : Prop :=
  ∀ x a b, r x a → r x b → a = b

/-- If the source has at most one result per index and every continuation does too,
so does their composition. Uniqueness first identifies the intermediate results,
then identifies the final results. -/
theorem bind_single {r : Family X A} {k : A → Family X B}
    (hr : Single r) (hk : ∀ a, Single (k a)) : Single (bind r k) := by
  rintro x b c ⟨a, ha, hb⟩ ⟨d, hd, hc⟩
  cases hr x a d ha hd
  exact hk a x b c hb hc

/-- Project each possible result through a function, retaining its original index. -/
def project (r : Family X A) (f : A → B) : Family X B :=
  fun x b => ∃ a, r x a ∧ f a = b

/-- Derive both coordinates from one witness, even if an index admits several witnesses. -/
def joint {C : Type} (r : Family X A) (f : A → B) (g : A → C) :=
  project r fun a => (f a, g a)

/-- Copying one witness twice can only produce equal coordinates at any index. -/
theorem joint_diag (r : Family X A) (x : X) (a b : A)
    (h : joint r id id x (a,b)) : a = b := by
  obtain ⟨_, _, eq⟩ := h
  cases eq
  rfl

/-! To model a determined answer use {lean}`graph (fun n : Nat => n + 1)`.
Use {name}`joint` when two observations refer to one result.
Use {name}`pair` for independent witnesses at the same index. -/
end Indexed
end BelayFoundations
