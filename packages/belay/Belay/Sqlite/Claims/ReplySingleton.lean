import Belay.Sqlite.Program.Reply

set_option doc.verso true

/-! A ranked result can permit a single list even when some rows tie.
Test the complete prefix without generating permutations. -/

namespace Belay.Sqlite.Reply
open Belay.Sqlite.Model

/-- For any statement predicate and ranking with a unique list, a reply
is allowed for that ranking exactly when it returns the sample rows.
Proof sketch: the sample is an arrangement. Uniqueness forces each
allowed list to equal it, and the descriptor excludes errors and counts. -/
theorem allowed_rows_iff_of_unique {permits : Bags.Ranked (List Value) → Prop}
    {r : Bags.Ranked (List Value)} (unique : r.uniqueRows = true) (reply : Reply) :
    Allowed permits (.rows r) reply ↔ reply = .rows (sampleRows r) := by
  obtain ⟨xs, _, fixed⟩ := (ND.certain_iff _).mp (r.uniqueRows_iff.mp unique)
  constructor
  · intro allowed
    cases reply with
    | rows ys => exact congrArg Reply.rows ((fixed ys allowed).trans (fixed _ (arrange_sampleRows r)).symm)
    | done | error => contradiction
  · rintro rfl
    exact arrange_sampleRows r

/-- A proof about the sampled list extends to every arrangement after the
full-prefix test succeeds. Proof sketch: each row reply then equals the sample. -/
theorem all_of_unique {r : Bags.Ranked (List Value)} {post : List (List Value) → Prop}
    (unique : r.uniqueRows = true) (checked : post (sampleRows r)) :
    ∀ xs, r.arrange xs → post xs := by
  intro xs arr
  have eq := (allowed_rows_iff_of_unique (permits := fun _ => False) unique (.rows xs)).mp arr
  rwa [Reply.rows.inj eq]

end Belay.Sqlite.Reply
