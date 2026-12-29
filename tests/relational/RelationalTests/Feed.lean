import BelayRelational.Order.Laws

set_option doc.verso true

/-! Page selection on a feed where every accepted value precedes every rejection. -/
namespace Feed
open Belay.Relational
variable {A : Type}

/-- Short circuit before touching the source, then test only the candidate window. -/
def page (keep : A → Bool) (xs : List A) (d n : Nat) :=
  if n = 0 then [] else ((xs.drop d).take n).filter keep

/-- Moving a general WHERE past OFFSET can lose the entire page. -/
example : page id [false,true] 0 1 ≠ (([false,true].filter id).drop 0).take 1 := by decide

/-- Distinguish source cell visits from predicate evaluations. -/
structure Trace (A : Type) where
  /-- Accepted rows from the requested window. -/
  rows : List A
  /-- Source cells visited, including skipped rows. -/
  visits : Nat
  /-- Predicate calls after the offset. -/
  calls : Nat
  deriving Repr

/-- Count a skipped cell or a tested row. -/
def step (t : Trace A) (test : Option (A × Bool)) : Trace A :=
  match test with
  | none => {t with visits := t.visits + 1}
  | some (a,b) => ⟨if b then a :: t.rows else t.rows,t.visits+1,t.calls+1⟩

/-- Structural instrumented feed. Only the test branch applies keep. -/
def walk (keep : A → Bool) : List A → Nat → Nat → Trace A
  | _, _, 0 => ⟨[],0,0⟩
  | [], _, _ => ⟨[],0,0⟩
  | _ :: xs, d+1, n+1 => step (walk keep xs d (n+1)) none
  | a :: xs, 0, n+1 => step (walk keep xs 0 n) (some (a,keep a))

/-- The measured iterator implements the pure window and describes both costs.
Proof sketch. Induct on the source, then split on the limit and offset.
Each recursive step either skips one cell or applies the predicate once. -/
theorem measured (keep : A → Bool) (xs : List A) (d n : Nat) :
    let t := walk keep xs d n
    t.rows = page keep xs d n ∧
    t.visits = (if n = 0 then 0 else min xs.length (d+n)) ∧
    t.calls = min (xs.length - d) n := by
  induction xs generalizing d n with
  | nil => cases n <;> simp [walk,page]
  | cons a xs ih =>
    cases n with
    | zero => simp [walk,page]
    | succ n =>
      cases d with
      | zero =>
        obtain ⟨row,v,c⟩ := ih 0 n
        simp [walk,step,row,v,c,page,List.filter_cons]
        split <;> simp_all [page] <;> omega
      | succ d =>
        obtain ⟨row,v,c⟩ := ih d (n+1)
        simp [walk,step,row,v,c,page]
        omega

/-- Run a filter-before-offset plan through the very same meter. -/
def prior (keep : A → Bool) (xs : List A) (d n : Nat) : Trace A :=
  let t := walk keep xs 0 (d+n)
  {t with rows := t.rows.drop d}

/-- Extend only the right edge of a page by peers of the last returned row.
The supplied order is already resolved. The original offset stays consumed. -/
def withTies (q : Order.Ranking A) [DecidableRel q.le] (xs : List A) (d n : Nat) :=
  let rest := xs.drop d
  let front := rest.take n
  match front.getLast? with
  | none => []
  | some last => front ++ (rest.drop n).takeWhile fun a => decide (q.le a last ∧ q.le last a)

/-- For a cut inside a peer block, precisely the remaining peers extend
the right edge. Peers before the offset never return. -/
theorem tied_edge (q : Order.Ranking A) [DecidableRel q.le] (xs : List A) (d : Nat)
    (front peers later : List A) (last : A)
    (cut : xs.drop d = front ++ (peers ++ later))
    (endRow : front.getLast? = some last)
    (same : ∀ a ∈ peers, q.peers.r a last)
    (stop : ∀ a ∈ later, ¬ q.peers.r a last) :
    withTies q xs d front.length = front ++ peers := by
  let test := fun a => decide (q.le a last ∧ q.le last a)
  have tail : later.takeWhile test = [] := by
    cases later with
    | nil => rfl
    | cons a t =>
      exact List.takeWhile_cons_of_neg (by
        intro h
        exact stop a List.mem_cons_self (of_decide_eq_true (p := q.le a last ∧ q.le last a) h))
  have ok : ∀ a ∈ peers, test a := fun a ha => decide_eq_true (same a ha)
  simp only [withTies,cut,List.take_left,List.drop_left,endRow]
  rw [List.takeWhile_append_of_pos ok,tail,List.append_nil]

/-- The measured prefix plan tests every visited row, including skipped rows. -/
theorem prior_cost (keep : A → Bool) (xs : List A) (d n : Nat) :
    (prior keep xs d n).calls = min xs.length (d+n) := by
  exact (measured keep xs 0 (d+n)).2.2

end Feed
