import BelayRelational.Order.Partition

set_option doc.verso true

/-! A downstream client can select, arrange and partition with definitions alone. -/
namespace PublicClient
open Belay.Relational
variable {A I K : Type} [DecidableEq K]

/-- Select a section after the relation becomes known. -/
def resolve (k : A → K) (r : Family I A) (codes : List (K × Nat)) : Keys.Section k r :=
  Keys.chooseMod k r codes

/-- A decoded layout can be partitioned directly, with no reconstruction of validity. -/
def partition (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A) (n : Nat)
    (k : A → K) (c : K) :
    Order.Layout (Keys.fiber k r c) BelayFoundations.Order.free [] :=
  (Order.Peers.arrange q r n).partition k c

/-- The selector must use the first entry for a repeated label. -/
example : Keys.position [(1,4),(1,3)] 1 = 4 := by decide
/-- A missing label defaults to the first position. -/
example : Keys.position [(1,4)] 2 = 0 := by decide
end PublicClient
