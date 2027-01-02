import BelaySqlite.ReadDelivery
import BelaySqlite.ReadOrderLaws

set_option doc.verso true

/-! Select one result and observe one list of rows from that result.
The empty result has a successful delivery even when it has no groups. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model BelayFoundations.Exec

/-- For every pair of programs, interpreting sequential execution binds
their allowed ends in the same public world. Proof sketch: specialize
the interpretation law. A gap bypasses the rest of the program. -/
theorem allowed_bind {α β : Type} (p : Program Ops α) (k : α → Program Ops β) :
    allowed (p.bind k) = Spec.bind (allowed p) (fun x => allowed (k x)) := by
  apply interpret_bind (rules (O := Ops) policy)
  intro X Y why f
  funext u e
  apply propext
  change (∃ o : End X, End.gap why = o ∧ _) ↔ End.gap why = e
  simp

/-- At every public world, any end of a continuation after selection
comes from one selected member and conversely. No other branch can stop.
Proof sketch: eliminate the intermediate end by the membership law. -/
theorem allowed_selectOne_bind {α β : Type} (key : Decision) (x : α) (xs : List α)
    (k : α → Program Ops β) (u : World Public) (e : End β) :
    allowed ((selectOne key x xs).bind k) u e ↔ ∃ y ∈ x :: xs, allowed (k y) u e := by
  rw [allowed_bind, Spec.bind]
  simp only [allowed_selectOne]
  constructor
  · rintro ⟨_, ⟨y, mem, rfl⟩, h⟩
    exact ⟨y, mem, h⟩
  · rintro ⟨y, mem, h⟩
    exact ⟨_, ⟨y, mem, rfl⟩, h⟩

/-- At every public world an empty list of alternatives admits just a gap.
Otherwise the admitted ends are exactly the row lists arranged from one
listed alternative. Proof sketch: separate the empty case, then compose
the selection and arrangement laws. -/
theorem allowed_deliver (key : Decision) (choices : List (List (List (List Value))))
    (u : World Public) (e : End (List (List Value))) :
    allowed (deliver key choices) u e ↔
      (choices = [] ∧ e = .gap "No ranked result") ∨
      ∃ groups ∈ choices, ∃ rows, Arranged groups rows ∧ e = .value rows := by
  cases choices with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, or_false, true_and]
    exact eq_comm
  | cons first rest => simp [deliver, allowed_selectOne_bind, allowed_arrange]

/-- With at least one result, zero replay delivers the first alternative
flattened in its supplied order, for every public world. Proof sketch:
follow the first alternative and then replay each insertion at zero. -/
theorem replay_deliver (key : Decision) (first : List (List (List Value)))
    (rest : List (List (List (List Value)))) (u : World Public) :
    replay (world u (fun _ => 0)) (deliver key (first :: rest)) = .value first.flatten := by
  unfold replay
  rw [deliver, run_bind]
  rw [show run (world u (fun _ => 0)) (selectOne key first rest) = _ from replay_selectOne key first rest u]
  exact replay_arrange _ _ _

/-- With no result to select, zero replay gives the same gap for every
public world. Proof sketch: there is no decision to execute. -/
theorem replay_deliver_empty (key : Decision) (u : World Public) :
    replay (world u (fun _ => 0)) (deliver key []) = .gap "No ranked result" := by rfl

end BelaySqlite.Read
