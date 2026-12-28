import BelayFoundations.Laws.App

set_option doc.verso true

namespace BelayFoundations

/-! Running an application on a part of ordinary state, with public observation laws. -/
namespace Application
open Exec

/-- A lens reads one part and replaces it without disturbing its context. -/
structure Lens (S A : Type) where
  /-- Extract a field, for example a single balance. -/
  read : S → A
  /-- Update a field while retaining its context. -/
  put : S → A → S
  /-- Reading after any replacement returns the replacement. -/
  read_put : ∀ s a, read (put s a) = a
  /-- Replacing the current value in any state leaves that state unchanged. -/
  put_read : ∀ s, put s (read s) = s
  /-- For every state and two replacements only the second replacement matters. -/
  put_put : ∀ s a b, put (put s a) b = put s b

variable {S A B C E : Type} {I : Interface}

/-- Follow two addresses, from a larger state into a nested part. -/
def Lens.comp (l : Lens S A) (m : Lens A B) : Lens S B where
  read s := m.read (l.read s)
  put s b := l.put s (m.put (l.read s) b)
  read_put s b := by rw [l.read_put, m.read_put]
  put_read s := by rw [m.put_read, l.put_read]
  put_put s a b := by rw [l.read_put, m.put_put, l.put_put]

/-- Indexing a total map gives a lens for any valid key. -/
def Lens.atKey {K : Type} [DecidableEq K] (i : K) : Lens (K → A) A where
  read f := f i
  put f a j := if j = i then a else f j
  read_put f a := by simp
  put_read f := by funext j; by_cases h : j = i <;> simp [h]
  put_put f a b := by funext j; by_cases h : j = i <;> simp [h]

/-- Return the actual local successor even when a modeled error escapes. -/
def zoom (l : Lens S A) (p : App I A E B) : App I S E B :=
  ExceptT.mk fun s n => (lower p (l.read s) n).bind fun out =>
    .ret ((out.1.1, l.put s out.1.2), out.2)

/-- Reconstruct only the surrounding state of a local observation. -/
def Reply.embed (l : Lens S A) (s : S) : Reply A E B → Reply S E B
  | .success b a n => .success b (l.put s a) n
  | .failure e a n => .failure e (l.put s a) n
  | .gap why => .gap why

/-- For any command and lens, observing the focused action equals embedding the local result in the entry state. Split on the local outcome after the bind equation. -/
theorem obs_zoom (w : World I) (l : Lens S A) (p : App I A E B) (s : S) (n : Nat) :
    observe w (zoom l p) s n = (observe w p (l.read s) n).embed l s := by
  change describe (run w ((lower p (l.read s) n).bind _)) = _
  rw [run_bind]
  unfold observe
  generalize run w (lower p (l.read s) n) = out
  match out with
  | .value ((.ok _, _), _) | .value ((.error _, _), _) | .gap _ => rfl

/-- For any two nested lenses, focusing any action twice gives the same observation as focusing along their composite. Expand both observations and compare each local result. -/
theorem zoom_comp (w : World I) (l : Lens S A) (m : Lens A B)
    (p : App I B E C) (s : S) (n : Nat) :
    observe w (zoom l (zoom m p)) s n = observe w (zoom (l.comp m) p) s n := by
  rw [obs_zoom, obs_zoom, obs_zoom]
  simp only [Lens.comp]
  cases observe w p (m.read (l.read s)) n <;> rfl

/-- For any lens and action, placing the transaction inside or outside the focus gives equal observations. On failure writing back the original part restores the state. -/
theorem zoom_atomic (w : World I) (l : Lens S A) (p : App I A E B) (s : S) (n : Nat) :
    observe w (atomic (zoom l p)) s n = observe w (zoom l (atomic p)) s n := by
  rw [obs_atomic, obs_zoom, obs_zoom, obs_atomic]
  cases observe w p (l.read s) n <;> simp [Reply.embed, Reply.transaction, l.put_read]

/-- For every state and replacement value, replacing the part preserves the given observation. -/
def Lens.Frames (l : Lens S A) (view : S → C) := ∀ s a, view (l.put s a) = view s

/-- The view of a successful or failed successor equals its original value. A gap requires nothing. -/
def Reply.Preserves (view : S → C) (s : S) : Reply S E B → Prop
  | .success _ t _ | .failure _ t _ => view t = view s
  | .gap _ => True

/-- For every focused action and every view preserved by all replacements, a success or error preserves the initial view. A gap requires nothing. Apply {name}`obs_zoom` and inspect the local result. -/
theorem zoom_frame (w : World I) (l : Lens S A) (p : App I A E B) (s : S) (n : Nat)
    {view : S → C} (h : l.Frames view) :
    (observe w (zoom l p) s n).Preserves view s := by
  rw [obs_zoom]
  cases observe w p (l.read s) n <;> simp [Reply.Preserves, Reply.embed, h _ _]

end Application

namespace Application
open Exec
variable {S A B E : Type} {I : Interface}

/-- Observe just the changed part and the reply, dropping the surrounding context. -/
def Reply.project (l : Lens S A) : Reply S E B → Reply A E B
  | .success b s n => .success b (l.read s) n
  | .failure e s n => .failure e (l.read s) n
  | .gap why => .gap why

/-- Given equal local views in two states, projecting the first focused outcome equals running the local action on the second view. Use the read after write law in both modeled cases. -/
theorem zoom_local (w : World I) (l : Lens S A) (p : App I A E B)
    (s t : S) (n : Nat) (eq : l.read s = l.read t) :
    (observe w (zoom l p) s n).project l = observe w p (l.read t) n := by
  rw [obs_zoom, eq]
  cases observe w p (l.read t) n <;> simp [Reply.embed, Reply.project, l.read_put]

end Application

namespace Application.Lens
variable {S A B C : Type}

/-- Two parts are separated if every replacement in either leaves the other
view unchanged. This says nothing about hidden fields outside both views. -/
def Separated (l : Lens S A) (r : Lens S B) := l.Frames r.read ∧ r.Frames l.read

/-- Different keys of any total map are separated. A write tests only its
own key, so each of the two opposite lookups skips the write. -/
theorem separate_keys {K : Type} [DecidableEq K] {i j : K} (h : i ≠ j) :
    Separated (atKey (A := A) i) (atKey j) := by
  simp [Separated, Frames, atKey, h, Ne.symm h]

/-- Every pair of separated parts stays separated inside any larger state.
Read back the modified parent, then apply separation to its local views. -/
theorem Separated.inside {l : Lens A B} {r : Lens A C}
    (h : Separated l r) (parent : Lens S A) :
    Separated (parent.comp l) (parent.comp r) := by
  constructor
  · intro s a
    simp only [comp, parent.read_put, h.1 _ _]
  · intro s b
    simp only [comp, parent.read_put, h.2 _ _]

end Application.Lens
end BelayFoundations
