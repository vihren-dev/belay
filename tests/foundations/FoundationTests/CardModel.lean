import BelayFoundations.App
import BelayFoundations.Collection.Request

set_option doc.verso true

/-! Three cards with one shared, deferred shuffle. -/
namespace Cards
open BelayFoundations Exec Application Deferred

/-- Three distinct cards make every order observable with a small finite search. -/
inductive Card where
  /-- First printed card. -/
  | a
  /-- Second printed card. -/
  | b
  /-- Third printed card. -/
  | c
  deriving DecidableEq, Repr

/-- The unshuffled deck in printed order. -/
def deck : List Card := [.a, .b, .c]

/-- The answer to a shuffle question: any order of the whole deck. -/
abbrev Order := { cards : List Card // cards.Perm deck }

/-- Each shuffle has its own identity. Every query about one shuffle asks the same question. -/
abbrev Shuffling : Interface := ⟨Key, fun _ => Order⟩

/-- The table keeps the shuffle as a saved computation and the cards as views of its result. -/
structure Table where
  /-- A saved reference shared by all observations until the next shuffle. -/
  shuffle : Program Shuffling Order
  /-- All remaining cards in that same order. -/
  cards : Collection Order Card

/-- The full deck, in the order that a shuffle question will give. -/
def Table.shuffled (shuffle : Program Shuffling Order) : Table where
  shuffle := shuffle
  cards := .shuffled deck (·.val) (·.property)

/-- A new deck is in the printed order. -/
def newDeck : Table := .shuffled (.ret ⟨deck, .refl _⟩)

/-- Remove the first card of a shared order, without a decision which card that is. The number of
remaining cards stays known. -/
def Table.withoutTop (t : Table) : Table := { t with cards := t.cards.tail }

/-- Actions that either change the table or inspect the current order. -/
inductive Request where
  /-- Replace the deck with a fresh order. -/
  | shuffle
  /-- Inspect the head. -/
  | peek
  /-- Locate a card in the remaining deck. -/
  | position (card : Card)
  /-- Report and remove the head. -/
  | draw
  /-- Count remaining cards. -/
  | size
  deriving DecidableEq, Repr

/-- Observations include absent cards after the deck is exhausted. -/
inductive Answer where
  /-- The shuffle was saved. -/
  | done
  /-- The top card, if present. -/
  | card (c : Option Card)
  /-- The zero-based position, if present. -/
  | position (index : Option Nat)
  /-- Number of remaining cards. -/
  | count (n : Nat)
  deriving DecidableEq, Repr

/-- No request can fail, so no modeled error exists. -/
abbrev Command := App Shuffling Table Empty

/-- The handler. A view that is already known asks no question about the shuffle. -/
def handle : Request → Command Answer
  | .shuffle => do
    let shuffle ← fresh 0 0 0 fun key => Program.query (I := Shuffling) key
    set (Table.shuffled shuffle)
    pure .done
  | .peek => do
    let table ← get
    let top ← force (table.cards.first.demand table.shuffle)
    pure (.card top)
  | .position card => do
    let table ← get
    let index ← force ((table.cards.ordered.map (List.idxOf? card)).demand table.shuffle)
    pure (.position index)
  | .draw => do
    let table ← get
    let top ← force (table.cards.first.demand table.shuffle)
    set table.withoutTop
    pure (.card top)
  | .size => do
    let table ← get
    let n ← force (table.cards.count.demand table.shuffle)
    pure (.count n)

end Cards
