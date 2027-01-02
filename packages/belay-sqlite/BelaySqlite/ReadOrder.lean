import BelaySqlite.Decision

set_option doc.verso true

/-! Deliver ranked rows without constructing the set of possible orders.
Each occurrence has its own insertion position among the rows that follow it.
Positions are private. The public world remains available to the caller. -/

namespace BelaySqlite.Read
open BelayFoundations.Exec

variable {α β : Type}

/-- Choose a hidden index from zero through the given upper bound.
For a singleton domain, resume immediately without a log entry. The bound
replaces the input key's {name}`Decision.last`. -/
def chooseIndex (key : Decision) (last : Nat) (k : Fin (last + 1) → Program Ops β) : Program Ops β :=
  if last = 0 then k 0 else .ask (.choose { key with last }) k

/-- Select one occurrence from a nonempty list, for example a representative
of a tie. Use the head directly when the representative is fixed. -/
def selectOne (key : Decision) (x : α) (xs : List α) : Program Ops α :=
  chooseIndex key xs.length fun i => .ret ((x :: xs).get i)

/-- Pass one permutation of a group to a continuation. The length argument
avoids repeated length scans. Supply the actual length with a reflexive
proof, or use {lit}`arrange` for direct delivery. Each occurrence reserves
one site, starting at {name}`Decision.site`. Inserting at zero preserves order. -/
def permuteThen (key : Decision) :
    (xs : List α) → (n : Nat) → xs.length = n → (List α → Program Ops β) → Program Ops β
  | [], _, _, k => k []
  | x :: xs, n, h, k =>
    chooseIndex key (n - 1) fun i =>
      permuteThen { key with site := key.site + 1 } xs (n - 1) (by simp [← h])
        fun ys => k (ys.insertIdx i.val x)

/-- Pass the concatenated rank groups to a continuation. The continuation
receives the same chosen order for every subsequent use, for example both
offset and limit. Use a fresh range of sites for each separate delivery. -/
def arrangeThen (key : Decision) : List (List α) → (List α → Program Ops β) → Program Ops β
  | [], k => k []
  | g :: gs, k =>
    let n := g.length
    permuteThen key g n rfl fun first =>
      arrangeThen { key with site := key.site + n } gs fun rest => k (first ++ rest)

/-- Deliver all rows in rank order, with an independent hidden permutation
inside each tie. Use one group for an unordered result and singleton groups
for a fixed order. The caller reserves one consecutive site per occurrence
starting at the input key's site. Other address fields stay fixed and the
domain is derived from the remaining group size. -/
def arrange (key : Decision) (groups : List (List α)) : Program Ops (List α) :=
  arrangeThen key groups .ret

end BelaySqlite.Read
