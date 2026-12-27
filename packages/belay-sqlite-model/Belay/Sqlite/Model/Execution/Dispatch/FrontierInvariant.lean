module

public import Belay.Sqlite.Model.Execution.Dispatch.InspectFrontierLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InspectFrontier
import all Belay.Sqlite.Model.Execution.Dispatch.RowFrontier
import all Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearch

public section

set_option doc.verso true

/-! Package the slot condition with history membership so that clients
can chain inspections without an assumption about hidden candidates. -/

namespace Belay.Sqlite.Model.RowFrontier
open Belay.Core.Symbolic

/-- For every completion, {name}`denote` is contained in the original
history. A complete frontier also contains the original history. Every
retained slot is well formed. Empty completion types impose only the
slot condition. Empty frontiers require no forward or slot witnesses. -/
@[expose] def Valid {E : Type} (f : RowFrontier) (original : E → ND SqliteSystem) : Prop :=
  History original f.denote f.complete ∧
  ∀ c ∈ f.slots, LayoutAssignment.WellFormed c.components c.system

/-- Every supplied list gives a {name}`Valid` frontier for that list
at every completion. The empty list satisfies this as well.
Proof sketch: use {name}`denote_start` and the empty assignments. -/
theorem valid_start {E : Type} (systems : List SqliteSystem) :
    (start systems).Valid (fun _ : E => fun s => s ∈ systems) := by
  constructor
  · rw [denote_start]
    exact History.start _
  · intro c mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    simp [LayoutAssignment.WellFormed, LayoutAssignment.sample]

/-- Every retained slot after {name}`inspect` already belonged to the
input frontier for every handle, field projection, requested reply
and storage limit. An empty result imposes no condition.
Proof sketch: use selection soundness and invert the single-slot
inspection, which returns either the same slot or no reply. -/
theorem inspect_subset {α : Type} [DecidableEq α] (f : RowFrontier)
    (id : Int) (read : Inspection α) (wanted : α) (limit : Option Nat) :
    (f.inspect id read wanted limit).next.slots ⊆ f.slots := by
  intro c mem
  have hit := (Selection.collect_correct wanted
    (f.slots.map (inspected id read)).flatten limit).sound c mem
  obtain ⟨xs, belongs, pair⟩ := List.mem_flatten.mp hit
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp belongs
  cases eq : read (d.system.inspect id) <;> simp [inspected, eq] at pair
  exact pair.2 ▸ hd

/-- For any input frontier, search schedule, projection, stop, observation
and limit, if all returned candidates are well formed, then every retained
slot is well formed. No proof is needed for slots outside the selection
or when an entry returns an invalid candidate. Proof sketch: recover the
entry for each retained representative and use its successor invariant. -/
theorem compareResults_wellFormed {C : Type} [DecidableEq α] [DecidableEq β] (f : RowFrontier)
    (entries : List C) (search : C → RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) (limit : Option Nat)
    (wf : ∀ c ∈ entries, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    ∀ d ∈ (f.compareResults (entries.map search) p stop wanted limit).next.slots,
      LayoutAssignment.WellFormed d.components d.system := by
  intro d mem
  have hit := (Selection.collect_correct wanted
    ((entries.map search).flatMap fun (r : RowSearch) => r.project p stop wanted) limit).sound d mem
  obtain ⟨r, hr, pair⟩ := List.mem_flatMap.mp hit
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  exact (search c).observed_wellFormed p stop (wf c hc) wanted d
    ((search c).project_correct p stop wanted |>.sound _ pair)

/-- For any projection, stop, observation and retention bound, a
well-formed successor list for each search gives well-formed retained
slots. An empty frontier requires no witness. Proof sketch: use
{name}`compareResults_wellFormed` with the original input slots. -/
theorem check_wellFormed [DecidableEq α] [DecidableEq β] (f : RowFrontier)
    (search : RowCandidate → RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) (limit : Option Nat)
    (wf : ∀ c ∈ f.slots, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    ∀ d ∈ (f.check search p stop wanted limit).next.slots,
      LayoutAssignment.WellFormed d.components d.system := by
  exact f.compareResults_wellFormed f.slots search p stop wanted limit wf

end Belay.Sqlite.Model.RowFrontier
