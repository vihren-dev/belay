module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionObservation
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionObservation
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws

public section

set_option doc.verso true

/-! Prove that a compact candidate has one connection observation
even when it represents many possible table contents. -/

namespace Belay.Sqlite.Model

/-- For every candidate and represented system, {name}`SqliteSystem.inspect`
returns the same observation at every handle number as in the candidate
witness, including an absent handle. No claim concerns systems outside
{name}`RowCandidate.representation`. Proof sketch: a successful rebuild
either leaves the witness unchanged or installs rows without modifying
the bindings, counters or presence of a transaction snapshot. -/
theorem RowCandidate.inspect_eq {c : RowCandidate} {s : SqliteSystem}
    (mem : RowCandidate.representation.γ c s) (id : Int) :
    s.inspect id = c.system.inspect id := by
  obtain ⟨a, _, rebuild⟩ := mem
  unfold LayoutAssignment.rebuild at rebuild
  split at rebuild
  · split at rebuild
    · cases rebuild; rfl
    · cases rebuild
      unfold SqliteSystem.inspect
      rw [LayoutAssignment.lookup_install]
      cases c.system.handles.lookup id with
      | none => rfl
      | some h =>
        simp [SqliteHandle.observation, LayoutAssignment.onHandle, LayoutAssignment.onConnection]
  · contradiction

end Belay.Sqlite.Model
