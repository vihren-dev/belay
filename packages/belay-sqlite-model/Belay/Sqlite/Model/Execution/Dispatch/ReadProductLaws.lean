module

public import Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadTransferLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws

public section

set_option doc.verso true

/-! A singleton observation on a witness can stand for every member
of a product provided the same patch commutes with the call. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- For every base system, component list and target system,
{name}`RowCandidate.representation` relates the candidate to the target
if and only if some assignment satisfies {name}`LayoutAssignment.Realizes`
for that list and {name}`LayoutAssignment.rebuild` on the base returns
the target. If none does, the target is absent. Proof sketch: specialize the product to an empty prefix. -/
theorem RowCandidate.layout_iff (s : SqliteSystem) (cs : List SqliteComponent) (t : SqliteSystem) :
    representation.γ ⟨s, cs⟩ t ↔ ∃ a, Realizes cs a ∧ rebuild a s = some t := by
  simp [representation, choices]

/-- For all systems, components, replies and step functions, assume
the base step continues with one reply and successor. Each assignment
satisfying {name}`LayoutAssignment.Realizes` must rebuild on both systems.
For every such pair of reconstructions the step on the first must return
the same reply and the second system. Both calls have no additional
executions and no gap executions. Then for every output and target,
{name}`RowSearch.concrete` with these components satisfies
{name}`RowSearch.Represents` exactly when some input represented by
{name}`RowCandidate.representation` yields that pair in
{name}`SystemStep.reported`. There is no claim if either reconstruction
fails, a call ends or the required singleton equations fail.
Proof sketch: in each direction recover the assignment, rebuild it
on the other system and apply the singleton equation for this pair. -/
theorem RowSearch.read_product {s t : SqliteSystem} {cs : List SqliteComponent}
    {reply : Output} {step : SqliteSystem → SystemStep × List SystemExecution}
    (done : step s = (.continued reply t [], []))
    (before : ∀ a, Realizes cs a → ∃ u, rebuild a s = some u)
    (after : ∀ a, Realizes cs a → ∃ v, rebuild a t = some v)
    (commute : ∀ a, Realizes cs a → ∀ u v, rebuild a s = some u → rebuild a t = some v →
      step u = (.continued reply v [], []))
    (out : Output) (next : SqliteSystem) :
    (concrete (step s) cs).Represents out next ↔
      ∃ u, RowCandidate.representation.γ ⟨s, cs⟩ u ∧
        SystemExecution.mk out next ∈ SystemStep.reported (step u) := by
  rw [done]
  simp only [Represents, concrete, SystemStep.executions, List.map_cons, List.map_nil,
    List.mem_singleton, Prod.mk.injEq, RowCandidate.layout_iff]
  constructor
  · rintro ⟨_, ⟨rfl, rfl⟩, h⟩
    obtain ⟨a, real, right⟩ := (RowCandidate.layout_iff ..).mp h
    obtain ⟨u, left⟩ := before a real
    exact ⟨u, ⟨a, real, left⟩, by
      rw [commute a real u next left right]
      exact List.mem_cons_self⟩
  · rintro ⟨u, ⟨a, real, left⟩, member⟩
    obtain ⟨v, right⟩ := after a real
    rw [commute a real u v left right] at member
    simp only [SystemStep.reported, SystemStep.executions, List.mem_singleton,
      SystemExecution.mk.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    exact ⟨_, ⟨rfl, rfl⟩, (RowCandidate.layout_iff ..).mpr ⟨a, real, right⟩⟩

end Belay.Sqlite.Model
