module

import Belay.Sqlite.Model.Execution.Dispatch.ReadProductLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StableStorageLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ProbeProductLaws
public import Belay.Sqlite.Model.Execution.Dispatch.GroupLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ProbeProductLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws

public section

set_option doc.verso true

/-! Regrouping writes adds a component while preserving prior choices. -/

namespace Belay.Sqlite.Model
namespace LayoutAssignment

/-- For every stable system, well-formed component list and assignment
satisfying {name}`Realizes`, {name}`rebuild` succeeds and equals the
installation of that assignment. No claim follows for a missing premise.
Proof sketch: validity guarantees reconstruction. The only shortcut
skips an installation that {name}`SqliteSystem.StableStorage` makes redundant. -/
theorem rebuild_realized {cs : List SqliteComponent} {s : SqliteSystem} {a : LayoutAssignment}
    (wf : WellFormed cs s) (stable : s.StableStorage) (real : Realizes cs a) :
    rebuild a s = some (install (lookup a) s) := by
  obtain ⟨t, built⟩ := rebuild_exists wf real
  unfold rebuild at built ⊢
  split
  · rename_i checks
    split
    · rename_i same
      exact congrArg some (install_unchanged stable
        (fun x mem => eq_of_beq (List.all_eq_true.mp checks.2 x mem))
        (fun x mem => eq_of_beq (List.all_eq_true.mp same x mem))).symm
    · rfl
  · rename_i no
    rw [ite_eq_right no] at built
    contradiction

end LayoutAssignment
open LayoutAssignment

/-- For every stable base and two component lists, suppose the first
list and their concatenation are well-formed. A target belongs to
{name}`RowCandidate.representation` for the concatenation if and only
if it arises by installing a realized suffix on a system represented
by the first list. Failed premises give no guarantee.
Proof sketch: split the product, reconstruct the first component list
and use distinct addresses to commute the two installations. -/
theorem RowCandidate.append_iff {cs ds : List SqliteComponent} {s : SqliteSystem}
    (first : WellFormed cs s) (whole : WellFormed (cs ++ ds) s) (stable : s.StableStorage)
    (t : SqliteSystem) :
    representation.γ ⟨s, cs ++ ds⟩ t ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ ∃ a, Realizes ds a ∧ install (lookup a) u = t := by
  have join (a b : LayoutAssignment) (ha : Realizes cs a) (hb : Realizes ds b) :
      rebuild (a ++ b) s = some (install (lookup b) (install (lookup a) s)) := by
    have real := (RowGroup.realize_append cs ds _).mpr ⟨a, b, ha, hb, rfl⟩
    have built := rebuild_realized whole stable real
    have unique : ((a ++ b).map (·.location.address)).Nodup := by
      unfold rebuild at built
      split at built
      · exact (by assumption : _ ∧ _).1
      · contradiction
    rw [built, install_append, RowGroup.commute s unique]
  simp only [layout_iff, RowGroup.realize_append]
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, got⟩
    rw [join a b ha hb] at got
    exact ⟨_, ⟨a, ha, rebuild_realized first stable ha⟩, b, hb, Option.some.inj got⟩
  · rintro ⟨u, ⟨a, ha, got⟩, b, hb, rfl⟩
    rw [rebuild_realized first stable ha] at got
    cases got
    exact ⟨_, ⟨a, b, ha, hb, rfl⟩, join a b ha hb⟩

/-- For every active invocation, assume {name}`SqliteSystem.recordedCall`
on the witness continues with a first execution and any remaining
executions without gap results. Suppose {name}`SystemExecution.groupLayouts`
successfully groups them on the supplied locations. Assume stability of
the new base and well-formedness of the combined components.

For every execution, its reply equals the first reply and its system
belongs to the combined representation if and only if a listed execution
has its reply and installing some realized prior patch on that listed
successor yields its system. No claim follows for a refused grouping,
unavailable call or failed premise. Proof sketch: use the product law
to expose the old patch, then apply single-call grouping in both directions. -/
theorem SqliteSystem.group_product {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    {clock : Option Clock} {index : Nat} {params : List Value}
    {x : SystemExecution} {rest : List SystemExecution}
    {locations : List RowLocation} {added old : List SqliteComponent}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (call : s.recordedCall id key ctx clock index sql params =
      (.continued x.output x.next rest, []))
    (grouped : x.groupLayouts rest locations = some added)
    (wf : WellFormed (added ++ old) x.next) (stable : x.next.StableStorage)
    (y : SystemExecution) :
    (x.output = y.output ∧ RowCandidate.representation.γ ⟨x.next, added ++ old⟩ y.next) ↔
      ∃ z ∈ x :: rest, z.output = y.output ∧
        ∃ a, Realizes old a ∧ install (lookup a) z.next = y.next := by
  rw [RowCandidate.append_iff (SystemExecution.groupLayouts_wellFormed grouped) wf stable]
  have pairs := recordedCall_groupLayouts active call grouped
  constructor
  · rintro ⟨out, u, represented, changes⟩
    exact ⟨⟨y.output, u⟩, (pairs _).mpr ⟨out, represented⟩, rfl, changes⟩
  · rintro ⟨z, mem, out, changes⟩
    obtain ⟨same, rep⟩ := (pairs _).mp mem
    exact ⟨same.trans out, z.next, rep, changes⟩

/-- For every active invocation, assume {name}`SqliteSystem.recordedCall`
continues with a first execution, a list of alternatives and no gaps.
Require successful {name}`SystemExecution.groupLayouts`, stable storage
and well-formed products before and after grouping. For every realized
old assignment, require that calling after installation reports a pair
if and only if it arises from a witness execution by installing that
assignment on its successor and keeping its output. Then the grouped
reply satisfies {name}`RowSearch.Represents` for exactly the ordinary
pairs from inputs in {name}`RowCandidate.representation`. Failed premises
give no guarantee. Proof sketch: split off the old product, commute its
installation with the call and reconstruct the input witness in reverse. -/
theorem RowCandidate.group_exact {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    {clock : Option Clock} {index : Nat} {params : List Value}
    {x : SystemExecution} {rest : List SystemExecution}
    {locations : List RowLocation} {added old : List SqliteComponent}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (call : s.recordedCall id key ctx clock index sql params =
      (.continued x.output x.next rest, []))
    (grouped : x.groupLayouts rest locations = some added)
    (before : WellFormed old s) (initial : s.StableStorage)
    (wf : WellFormed (added ++ old) x.next) (stable : x.next.StableStorage)
    (transfer : ∀ a, Realizes old a → ∀ y, y ∈ SystemStep.reported
      ((install (lookup a) s).recordedCall id key ctx clock index sql params) ↔
      ∃ z ∈ x :: rest, z.output = y.output ∧ install (lookup a) z.next = y.next)
    (answer : Output) (next : SqliteSystem) :
    (RowSearch.mk [(x.output, ⟨x.next, added ++ old⟩)] none { evaluations := 1 }).Represents
      answer next ↔ ∃ u, representation.γ ⟨s, old⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  have pair := SqliteSystem.group_product active call grouped wf stable ⟨answer, next⟩
  constructor
  · rintro ⟨c, mem, rep⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    obtain ⟨z, inside, out, a, real, installed⟩ := pair.mp ⟨rfl, rep⟩
    exact ⟨_, (layout_iff ..).mpr ⟨a, real, rebuild_realized before initial real⟩,
      (transfer a real _).mpr ⟨z, inside, out, installed⟩⟩
  · rintro ⟨u, rep, mem⟩
    obtain ⟨a, real, built⟩ := (layout_iff ..).mp rep
    rw [rebuild_realized before initial real] at built
    cases built
    obtain ⟨z, inside, out, installed⟩ := (transfer a real _).mp mem
    obtain ⟨eq, represented⟩ := pair.mpr ⟨z, inside, out, a, real, installed⟩
    exact ⟨_, List.mem_singleton.mpr (Prod.ext eq.symm rfl), represented⟩

end Belay.Sqlite.Model
