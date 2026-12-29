import BelayFoundations.Collection.Request

set_option doc.verso true

/-! Connect pure observations to caller-owned questions in a Foundations world. -/
namespace Belay.Relational.Demand
open BelayFoundations Exec
variable {I : Interface} {X A B C : Type}

/-- Project one resolved value twice, for example to obtain a winner and its complement. Use a single
map for one projection. -/
def observe (d : Deferred X A) (f : A → B) (g : A → C) : Deferred X (B × C) :=
  d.map fun a => (f a, g a)

/-- Demand the caller's typed question only for a pending value. A known value returns directly. -/
def lower (q : I.Q) (d : Deferred (I.A q) A) : Program I A :=
  d.demand (Program.query q)

/-- Demand the first view and then the second in one world. Reused question IDs share an answer. To
avoid a second physical read, combine the two projections before lowering. -/
def pair (q : I.Q) (d : Deferred (I.A q) A)
    (r : I.Q) (e : Deferred (I.A r) B) : Program I (A × B) :=
  (lower q d).bind fun a => (lower r e).bind fun b => .ret (a,b)

/-! For a known price, {assert}`(observe (Deferred.known (7 : Nat) : Deferred Bool Nat) id Nat.succ).eval false = (7,8)`. -/

end Belay.Relational.Demand
