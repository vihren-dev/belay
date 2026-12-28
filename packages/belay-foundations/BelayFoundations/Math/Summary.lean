import BelayFoundations.Math.Indexed

set_option doc.verso true

/-! Determine when a summary suffices to answer a query and when it remains
sufficient after edits. Check a concrete updater against full recomputation. -/

namespace BelayFoundations
namespace Summary
variable {S R O E : Type}

/-- Two states hidden behind the same representation must have the same answer. -/
def Enough (repr : S → R) (q : S → O) :=
  ∀ s t, repr s = repr t → q s = q t

/-- Only representations in the image require an answer. -/
abbrev Image (repr : S → R) := {r : R // ∃ s, repr s = r}

/-- Package an actual representation with its reachability proof. -/
def encode (repr : S → R) (s : S) : Image repr := ⟨repr s, s, rfl⟩

/-- For any query and summary, sufficiency is equivalent to existence of a decoder
correct on every encoded state. Choose representatives to prove existence, with no
executable decoder implied. -/
theorem factor (repr : S → R) (q : S → O) :
    Enough repr q ↔ ∃ read : Image repr → O, ∀ s, read (encode repr s) = q s := by
  constructor
  · intro h
    exact ⟨fun r => q (Classical.choose r.property),
      fun s => h _ s (Classical.choose_spec (encode repr s).property)⟩
  · rintro ⟨read, ok⟩ s t e
    rw [← ok s, ← ok t, show encode repr s = encode repr t from Subtype.ext e]

/-- Every edit must preserve indistinguishability of represented states. -/
def Stable (repr : S → R) (step : S → E → S) :=
  ∀ e, Enough repr (fun s => repr (step s e))

/-- For every summary and edit function, stability is equivalent to existence of a correct
update on reachable summaries for every state and edit. Choose one representative
per reachable summary for the forward direction. Equal inputs give equal updates for the reverse. -/
theorem maintenance (repr : S → R) (step : S → E → S) :
    Stable repr step ↔ ∃ update : Image repr → E → Image repr,
      ∀ s e, update (encode repr s) e = encode repr (step s e) := by
  constructor
  · intro h
    exact ⟨fun r e => encode repr (step (Classical.choose r.property) e),
      fun s e => Subtype.ext (h e _ s (Classical.choose_spec (encode repr s).property))⟩
  · rintro ⟨update, ok⟩ e s t eq
    have same := congrArg (fun r => update r e) (show encode repr s = encode repr t from Subtype.ext eq)
    rw [ok, ok] at same
    exact congrArg Subtype.val same

/-- Include the empty continuation, which asks for the answer now. -/
def future (step : S → E → S) (q : S → O) (s : S) (es : List E) :=
  q (es.foldl step s)

/-- The mathematical summary reads the current answer at the empty continuation. -/
theorem current (step : S → E → S) (q : S → O) :
    Enough (future step q) q := fun _ _ h => congrFun h []

/-- For every edit function and query, {name}`future` is stable under every edit.
If two states agree on all future answers, they still agree after the same edit.
Prepend the edit to each continuation to apply the original agreement. -/
theorem shift (step : S → E → S) (q : S → O) : Stable (future step q) step :=
  fun e _ _ h => funext fun es => congrFun h (e :: es)

/-- Every sufficient stable representation distinguishes all distinguishable futures. -/
theorem minimal {repr : S → R} {step : S → E → S} {q : S → O}
    (read : Enough repr q) (update : Stable repr step) :
    Enough repr (future step q) := by
  intro s t same
  funext es
  induction es generalizing s t with
  | nil => exact read s t same
  | cons e es ih => exact ih _ _ (update e s t same)

/-- If reading is correct on every state and updating is correct for every state and edit,
then reading after any sequence of updates gives the original query after those edits.
Induct on the edits, restarting at the updated state. -/
theorem executable (repr : S → R) (step : S → E → S) (q : S → O)
    (read : R → O) (update : R → E → R)
    (query_ok : ∀ s, read (repr s) = q s)
    (update_ok : ∀ s e, update (repr s) e = repr (step s e)) (s : S) (es : List E) :
    read (es.foldl update (repr s)) = future step q s es := by
  induction es generalizing s with
  | nil => exact query_ok s
  | cons e es ih => rw [List.foldl_cons, update_ok]; exact ih _

/-! The full state is always sufficient, for example {lean}`Enough id Nat.succ`.
Use {name}`executable` to validate a smaller representation and its concrete updater. -/
end Summary
end BelayFoundations
