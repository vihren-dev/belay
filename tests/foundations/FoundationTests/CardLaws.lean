import BelayFoundations.Laws.Loop
import FoundationTests.CardModel

set_option doc.verso true

/-! In each world, every reply follows from one ordinary list of cards. -/
namespace Cards
open BelayFoundations Exec Application Deferred
open scoped Application.Laws

/-- Reading a view gives its value in the shared order and changes nothing. Apply {name}`run_demand` to the successful saved shuffle. -/
theorem obs_demand {A : Type} (w : World Shuffling) (t : Table) (n : Nat) (x : Order)
    (h : run w t.shuffle = .value x) (d : Deferred Order A) :
    observe w (force (d.demand t.shuffle) : Command A) t n = .success (d.eval x) t n := by
  simp [run_demand w h]

/-- The reference machine reads a world only at shuffle time and stores the resulting list. -/
def spec (w : World Shuffling) : Request → List Card → Nat → Answer × List Card × Nat
  | .shuffle, _, n => (.done, (w (LowLevel.key 0 n 0 0)).val, n + 1)
  | .peek, xs, n => (.card xs.head?, xs, n)
  | .position card, xs, n => (.position (xs.idxOf? card), xs, n)
  | .draw, xs, n => (.card xs.head?, xs.tail, n)
  | .size, xs, n => (.count xs.length, xs, n)

/-- The machine over a whole request list, by {name}`simulate`. -/
abbrev specAll (w : World Shuffling) :
    List Request → List Card → Nat → List Answer × List Card × Nat :=
  simulate (spec w)

/-- In this world the table stands for exactly these remaining cards, in this order. -/
def Holds (w : World Shuffling) (t : Table) (xs : List Card) : Prop :=
  ∃ x, run w t.shuffle = .value x ∧ t.cards.ordered.eval x = xs

/-- For every successfully evaluated shuffle, its realized order is the list represented by the table. -/
theorem shuffled_holds (w : World Shuffling) (p : Program Shuffling Order) (x : Order)
    (h : run w p = .value x) : Holds w (.shuffled p) x.val := ⟨x, h, rfl⟩

/-- For every request from related states the handler succeeds and matches the reply,
next identity and represented successor of the list machine. Split on the request
and apply the demand law to the same shuffle witness. -/
theorem handle_spec (w : World Shuffling) (r : Request) (t : Table) (xs : List Card) (n : Nat)
    (h : Holds w t xs) :
    ∃ u, observe w (handle r) t n = .success (spec w r xs n).1 u (spec w r xs n).2.2 ∧
      Holds w u (spec w r xs n).2.1 := by
  obtain ⟨x, hx, rfl⟩ := h
  cases r with
  | shuffle =>
    refine ⟨.shuffled (Program.query (I := Shuffling) (LowLevel.key 0 n 0 0)), ?_, _, rfl, rfl⟩
    simp [handle, fresh, spec]
  | peek =>
    refine ⟨t, ?_, x, hx, rfl⟩
    simp [handle, spec, run_demand w hx, Collection.first]
  | position card =>
    refine ⟨t, ?_, x, hx, rfl⟩
    simp [handle, spec, run_demand w hx]
  | draw =>
    refine ⟨t.withoutTop, ?_, x, hx, ?_⟩
    · simp [handle, spec, run_demand w hx, Collection.first]
    · simp [Table.withoutTop, spec]
  | size =>
    refine ⟨t, ?_, x, hx, rfl⟩
    simp [handle, spec, run_demand w hx, Collection.eval_count]

/-- In every world, from every table representing an initial list, every request sequence
gives exactly the replies and next identity of the list machine. The final table
represents its final list. There is no obligation for unrelated starting states.
Lift the one-request simulation through the list traversal. -/
theorem shared_order (w : World Shuffling) (rs : List Request) (t : Table) (xs : List Card)
    (n : Nat) (h : Holds w t xs) :
    ∃ u, observe w (rs.mapM handle) t n =
        .success (specAll w rs xs n).1 u (specAll w rs xs n).2.2 ∧
      Holds w u (specAll w rs xs n).2.1 :=
  mapM_simulation (handle_spec w) rs t xs n h

/-- The cards that the draws of a request list returned, in order. -/
def drawn : List Request → List Answer → List Card
  | .draw :: rs, .card (some top) :: ys => top :: drawn rs ys
  | .draw :: rs, .card none :: ys
  | .draw :: rs, .done :: ys
  | .draw :: rs, .position _ :: ys
  | .draw :: rs, .count _ :: ys
  | .shuffle :: rs, _ :: ys
  | .peek :: rs, _ :: ys
  | .position _ :: rs, _ :: ys
  | .size :: rs, _ :: ys => drawn rs ys
  | [], _ | _ :: _, [] => []

/-- For every request list with no shuffle, the list machine returns the initial cards
in order when its successful draws and remaining cards are concatenated.
Induct on requests, separating empty draws from successful ones. -/
theorem spec_draws (w : World Shuffling) (rs : List Request) (xs : List Card) (n : Nat)
    (same : .shuffle ∉ rs) :
    drawn rs (specAll w rs xs n).1 ++ (specAll w rs xs n).2.1 = xs := by
  induction rs generalizing xs n with
  | nil => rfl
  | cons r rs ih =>
    have later : .shuffle ∉ rs := fun m => same (.tail _ m)
    cases r with
    | shuffle => exact absurd (.head _) same
    | draw =>
      cases xs with
      | nil => simpa [simulate, spec, drawn] using ih [] n later
      | cons top cs => simpa [simulate, spec, drawn] using ih cs n later
    | peek => simpa [simulate, spec, drawn] using ih xs n later
    | position card => simpa [simulate, spec, drawn] using ih xs n later
    | size => simpa [simulate, spec, drawn] using ih xs n later

/-- Draws have no replacement: until the next shuffle, the drawn cards followed by the remaining
cards are the original order, whatever other queries are made between the draws. -/
theorem draws_follow_order (w : World Shuffling) (rs : List Request) (t : Table) (xs : List Card)
    (n : Nat) (h : Holds w t xs) (same : .shuffle ∉ rs) :
    ∃ answers u m rest, observe w (rs.mapM handle) t n = .success answers u m ∧
      Holds w u rest ∧ drawn rs answers ++ rest = xs := by
  obtain ⟨u, run, hu⟩ := shared_order w rs t xs n h
  exact ⟨_, u, _, _, run, hu, spec_draws w rs xs n same⟩

/-- {name}`shared_order` applies to the actual initial deck and any requests.
The saved computation is initially the printed order in every world. -/
example (w : World Shuffling) (rs : List Request) :
    ∃ u, observe w (rs.mapM handle) newDeck 0 =
        .success (specAll w rs deck 0).1 u (specAll w rs deck 0).2.2 ∧
      Holds w u (specAll w rs deck 0).2.1 :=
  shared_order w rs newDeck deck 0 ⟨⟨deck, .refl _⟩, rfl, rfl⟩

/-- {name}`Holds` excludes every table with a saved gap. Its pending peek
cannot produce a list machine reply. -/
example (w : World Shuffling) (why : String) (xs : List Card) :
    ¬ Holds w (.shuffled (.gap why)) xs := by
  rintro ⟨x, h, _⟩
  cases h

end Cards
