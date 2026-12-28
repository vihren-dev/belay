import FoundationTests.WarehouseSession
import FoundationTests.CardLaws

set_option doc.verso true

/-! The card client and its replay fixtures. The original protocol checks use these inputs. -/
namespace Cards
open BelayFoundations Exec Application Search Interactive

/-- The permutation ABC. -/
def abc : Order := ⟨[.a, .b, .c], by decide⟩
/-- The permutation ACB. -/
def acb : Order := ⟨[.a, .c, .b], by decide⟩
/-- The permutation BAC. -/
def bac : Order := ⟨[.b, .a, .c], by decide⟩
/-- The permutation BCA. -/
def bca : Order := ⟨[.b, .c, .a], by decide⟩
/-- The permutation CAB. -/
def cab : Order := ⟨[.c, .a, .b], by decide⟩
/-- The permutation CBA. -/
def cba : Order := ⟨[.c, .b, .a], by decide⟩

/-- The five nonidentity permutations. -/
def otherOrders : List Order := [acb, bac, bca, cab, cba]
/-- All permutations in enumeration order. -/
def orders : List Order := abc :: otherOrders

/-- Every permutation belongs to the enumeration. Use the fixed length to
check all triples against the permutation constraint. -/
theorem orders_complete (x : Order) : x ∈ orders := by
  obtain ⟨xs, h⟩ := x
  have len := h.length_eq
  match xs, len with
  | [p, q, r], _ =>
    revert h
    cases p <;> cases q <;> cases r <;> decide

/-- Every shuffle gives this order. -/
def always (x : Order) : World Shuffling := fun _ => x

/-- The first shuffle gives one order and all later shuffles another. -/
def pair (x y : Order) : World Shuffling := fun key => if key.index = 0 then x else y

/-- Each alternative order repeated for every question. -/
def otherWorlds : List (World Shuffling) := otherOrders.map always
/-- The six constant worlds cover a single shuffle. -/
def worlds : List (World Shuffling) := always abc :: otherWorlds

/-- The printed deck with its initial reservation supply. -/
def opening : Table × Nat := (newDeck, 0)

/-! # False claim -/

/-- Shuffle, look at the top card, draw it and look again. -/
def lookDrawLook : Program Shuffling ((Except Empty (List Answer) × Table) × Nat) :=
  lower ([Request.shuffle, .peek, .draw, .peek].mapM handle) newDeck

/-- False: "if the first card is A, the next card is B". -/
def nextIsB (r : (Except Empty (List Answer) × Table) × Nat) : Prop :=
  ∀ next, r.1.1 = .ok [.done, .card (some .a), .card (some .a), .card next] → next = some .b

/-- The next card after A need not be B under unrestricted shuffles.
Use the order ACB to refute the claim by execution. -/
theorem next_is_b_is_false : ¬ Always (fun _ => True) lookDrawLook nextIsB := by
  intro claim
  obtain ⟨r, eq, post⟩ := claim (always acb) trivial
  have actual : (match run (always acb) lookDrawLook with
      | .value r => some r.1.1
      | .gap _ => none) =
      some (.ok [.done, .card (some .a), .card (some .a), .card (some .c)]) := rfl
  rw [eq] at actual
  cases post _ (Option.some.inj actual)

/-- Search finds the counterexample by itself. The order comes from the path. -/
def counterexamples : List (List (List Card)) :=
  (advance (bounded worlds 64 64) 1000
    (beginFinite (always abc) otherWorlds lookDrawLook)).done.filterMap fun t =>
      match t.body with
      | .value ((.ok [_, .card (some .a), _, .card next], _), _) =>
        if next = some .b then none else some (t.hist.map (·.2.val)).eraseDups
      | .value ((.ok _, _), _) => none
      | .value ((.error e, _), _) => nomatch e
      | .gap _ => none

/-! # Direct execution -/

/-- The table as it is in one world: remaining cards, their count and next identity. The count is 0
only if it is pending and the shuffle is a gap. The handler never makes such a table. -/
def view (w : World Shuffling) (s : Table × Nat) : Option (List Card) × Nat × Nat :=
  (match run w s.1.shuffle with
    | .value x => some (s.1.cards.ordered.eval x)
    | .gap _ => none,
   match run w (s.1.cards.count.demand s.1.shuffle) with
    | .value n => n
    | .gap _ => 0, s.2)

/-- Run the handler from the opening table and report every answer and the final view. -/
def execute (w : World Shuffling) (rs : List Request) :
    Option (List Answer × Option (List Card) × Nat × Nat) :=
  match run w (lower (rs.mapM handle) opening.1 opening.2) with
  | .value ((.ok ys, t), n) => some (ys, view w (t, n))
  | .value ((.error e, _), _) => nomatch e
  | .gap _ => none

/-- Count the questions that a program asks when every answer is ABC. -/
def questions {A : Type} : Program Shuffling A → Nat
  | .ret _ => 0
  | .gap _ => 0
  | .ask _ k => 1 + questions (k abc)

/-- The count after a draw is a constant: it does not use the saved shuffle, whatever that is. -/
example (saved : Program Shuffling Order) :
    (Table.shuffled saved).withoutTop.cards.count.demand saved = .ret 2 := rfl

/-- The handler therefore answers a size request after a draw even if the shuffle is a gap, where
a peek is a gap. -/
example (w : World Shuffling) (why : String) (n : Nat) :
    let drawnOnce := (Table.shuffled (.gap why)).withoutTop
    observe w (handle .size) drawnOnce n = .success (.count 2) drawnOnce n ∧
      observe w (handle .peek) drawnOnce n = .gap why := ⟨rfl, rfl⟩

/-! # The protocol history -/

/-- A request with an optional observed reply. -/
abbrev Event := ClientSession.Event Request Answer

/-- See A on top, lose the reply to a draw, see B on top, and then A without another draw. -/
def protocol : List Event :=
  [⟨.shuffle, some .done⟩, ⟨.peek, some (.card (some .a))⟩, ⟨.draw, none⟩,
    ⟨.peek, some (.card (some .b))⟩, ⟨.peek, some (.card (some .a))⟩]

/-- Position queries, sizes and a second shuffle. -/
def longer : List Event :=
  [⟨.shuffle, none⟩, ⟨.position .c, some (.position (some 1))⟩, ⟨.draw, none⟩,
    ⟨.size, some (.count 2)⟩, ⟨.peek, some (.card (some .c))⟩, ⟨.shuffle, none⟩,
    ⟨.peek, some (.card (some .b))⟩]

/-- All 36 pairs, so that the second shuffle is independent of the first. -/
def pairWorlds : List (World Shuffling) :=
  orders.flatMap fun x => orders.map (pair x)

/-- Every pair of orders occurs at the first two shuffle keys in some
enumerated world. Build that world from the two witnesses of permutation coverage.
Later keys are outside this finite comparison. -/
theorem covers_pairs (x y : Order) :
    ∃ w ∈ pairWorlds, w (LowLevel.key 0 0 0 0) = x ∧ w (LowLevel.key 0 1 0 0) = y :=
  ⟨pair x y, List.mem_flatMap.mpr ⟨x, orders_complete x,
    List.mem_map.mpr ⟨y, orders_complete y, rfl⟩⟩, rfl, rfl⟩

/-- Finish replay and collect distinct remaining lists in world order. -/
def remaining (events : List (Event × Nat)) : List (List Card) :=
  let f := bounded worlds 64 64
  let s := advance f 1000 (ClientSession.replay f handle
    (beginFinite (always abc) otherWorlds (.ret (some opening))) events)
  ((Interactive.associations view worlds s).filterMap (·.2.1)).eraseDups

/-- The peek stopped after one node: its paths are split but none is finished. -/
def interrupted :=
  ClientSession.replay (bounded worlds 64 64) handle
    (beginFinite (always abc) otherWorlds (.ret (some opening)))
    [(⟨.shuffle, some .done⟩, 1000), (⟨.peek, some (.card (some .a))⟩, 1)]

/-- For all events, budgets, initial states and inhabited lists of worlds,
replay represents batch execution exactly. Apply the public replay theorem. -/
theorem replay_is_batch (w : World Shuffling) (ws : List (World Shuffling)) (s : Table × Nat)
    (events : List (Event × Nat)) :
    Exact (ClientSession.replay (bounded (w :: ws) 64 64) handle
        (beginFinite w ws (.ret (some s))) events)
      (ClientSession.batch handle (.ret (some s)) (events.map (·.1))) :=
  Interactive.replay_exact _ (ClientSession.next handle) _ (Interactive.start_exact _ _)

/-! # Independent shuffle decisions -/

/-- The original assignment permits every permutation at every key. -/
def independent : Contract (World Shuffling) Unit :=
  Contract.internal (fun _ => True) ⟨always abc, trivial⟩

/-- Two separate shuffles and observations. -/
def twoShuffles := lower ([Request.shuffle, .peek, .shuffle, .peek].mapM handle) newDeck

/-- A followed by B is possible in the original contract. Run the same handler
with ABC on the first key and BAC on the next key. -/
theorem two_shuffles_possible : Possibly independent.valid twoShuffles (fun r =>
    r.1.1 = .ok [.done, .card (some .a), .done, .card (some .b)]) :=
  ⟨pair abc bac, trivial, _, rfl, rfl⟩

/-- The six constant worlds cover a single question. Beyond that point leave
a residual. Completeness at the first question uses the permutation theorem. -/
def singleShuffleFinder : Finder independent.valid where
  next h q := match h with
    | [] => .ok (worlds.map fun w => w q)
    | _ :: _ => .error (.blocked "Supply independent shuffle answers")
  exact := by
    intro h q as _ e a
    cases h with
    | cons => cases e
    | nil =>
      cases e
      constructor
      · intro _
        exact ⟨always a, trivial, by simp [Agrees], rfl⟩
      · intro _
        have eq : worlds = orders.map always := rfl
        rw [eq]
        exact List.mem_map.mpr ⟨always a, List.mem_map.mpr ⟨a, orders_complete a, rfl⟩, rfl⟩

/-- {name}`Search.advance` must retain all six interrupted branches. A lack
of sampled A followed by B answers cannot refute the witness above. -/
def pendingSecond := advance singleShuffleFinder 1000
  (Search.start twoShuffles [] ⟨always abc, trivial, by simp [Agrees]⟩)

#guard pendingSecond.done.isEmpty && pendingSecond.blocked.length = 6 &&
  !Interactive.finished pendingSecond

-- Verify that each of the 36 independent pairs has a distinct observable assignment.
#guard (pairWorlds.map fun w =>
  (w (LowLevel.key 0 0 0 0), w (LowLevel.key 0 1 0 0))).eraseDups.length = 36

end Cards
