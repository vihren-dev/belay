module

public import Belay.Core.Symbolic.Exec

public section

set_option doc.verso true

/-! Inspect one delivery order at a time. Index the distinct occurrences
before fetching their payloads so equal values do not erase a choice. -/

namespace Belay.Sqlite.Model.Bags

/-- Count orders of a given number of occurrences. -/
@[expose] def orderCount : Nat → Nat
  | 0 => 1
  | n + 1 => n.succ * orderCount n

/-- Decode one index by inserting each head at the position specified
by its digit. Index zero gives the original order. Larger indices wrap. -/
@[expose] def orderAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | a :: xs, i =>
    if i = 0 then a :: xs else
    let tail := orderAt xs (i / xs.length.succ)
    let pos := i % xs.length.succ
    tail.take pos ++ a :: tail.drop pos

open Belay.Core.Symbolic

/-- Process the next index only after checking the remaining budget.
Stop immediately when the caller has enough answers, even for very
large domains. The count includes index zero. -/
@[expose] def foldIndices {A B : Type} (atIndex : Nat → B) (accept : A → B → Step A) :
    Nat → Nat → Nat → A → Progress A
  | _, 0, budget, acc => ⟨acc, budget, .exhausted⟩
  | _, _ + 1, 0, acc => ⟨acc, 0, .budget⟩
  | i, count + 1, budget + 1, acc =>
    match accept acc (atIndex i) with
    | .more next => foldIndices atIndex accept (i + 1) count budget next
    | .stop next => ⟨next, budget, .consumer⟩

/-- Inspect delivery orders one at a time. For example, a consumer
can stop once it has observed two distinct first rows. -/
@[expose] def foldOrders {A B : Type} (xs : List B) (accept : A → List B → Step A)
    (budget : Nat) (acc : A) : Progress A :=
  foldIndices (orderAt xs) accept 0 (orderCount xs.length) budget acc

/-- Collect the permitted prefix in delivery order. The caller must
check exhaustion before excluding an unseen order. -/
@[expose] def collectOrders {B : Type} (xs : List B) (budget : Nat) : Progress (List (List B)) :=
  let p := foldOrders xs (fun acc order => .more (order :: acc)) budget []
  { p with evidence := p.evidence.reverse }

end Belay.Sqlite.Model.Bags
