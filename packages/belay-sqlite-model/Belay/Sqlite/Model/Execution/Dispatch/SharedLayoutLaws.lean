module

public import Belay.Sqlite.Model.Execution.Dispatch.SharedLayouts
import all Belay.Sqlite.Model.Execution.Dispatch.SharedLayouts

public section

set_option doc.verso true

/-! Recover system equality from finite comparison and clock equality. -/

namespace Belay.Sqlite.Model.SqliteSystem

/-- For any two systems, if {name}`sameContext` succeeds and every pair
of handles with the same ID has equal clock functions, the systems are
equal. For example, two constant zero clocks meet the clock premise.
A failed check gives no conclusion, even for identical empty systems.

Proof sketch: success leaves a single common ID. At that ID, the clock
premise gives the only field equality missing from the check. -/
theorem eq_of_sameContext {a b : SqliteSystem}
    (same : a.sameContext b = true)
    (clocks : ∀ id h k, (id, h) ∈ a.handles → (id, k) ∈ b.handles →
      h.session.state.clock = k.session.state.clock) : a = b := by
  rcases a with ⟨files, left⟩
  rcases b with ⟨other, right⟩
  simp only [sameContext] at same
  split at same
  · rename_i i h j k
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at same
    obtain ⟨⟨hs, ks⟩, rfl, bindings, fk, recs, counters, ddl, triggers, saved, live, rfl⟩ := same
    have clock := clocks i h k (by simp) (by simp)
    rcases h with ⟨⟨⟨⟨_, _, _, _⟩, _, _⟩, _, _⟩, _, _⟩
    rcases k with ⟨⟨⟨⟨_, _, _, _⟩, _, _⟩, _, _⟩, _, _⟩
    simp_all
  · contradiction

end Belay.Sqlite.Model.SqliteSystem
