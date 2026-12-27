module

public import Belay.Sqlite.Model.Execution.Dispatch.ProbeProductLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PointSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import Belay.Sqlite.Model.Execution.Dispatch.ContinueLaws

public section

set_option doc.verso true

/-! The selected group may occur anywhere in the product. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- An unclassified prefix advances the index once per element.
Proof sketch: remove one skipped group at a time. -/
private theorem first_selected (left right : List RowGroup) (g : RowGroup)
    (id : Int) (h : SqliteHandle) (read : SchemaPlan) (params : List Value) (k : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k)) (i : Nat) :
    firstPoint id h read params i (left ++ g :: right) = some (i + left.length, g, some k) := by
  induction left generalizing i with
  | nil => simp [firstPoint, keyed]
  | cons a xs ih =>
    simp [firstPoint, skip a (by simp), ih (fun x mem => skip x (by simp [mem])), Nat.add_assoc,
      Nat.add_comm 1]

/-- Insert the probed group between the prefix and suffix. Keep every
group still pending, including the probed group, in that order.
A determined group has just one layout and needs no residual choice. -/
def RowGroup.afterProbe (left right : List RowGroup) (g : RowGroup) : List SqliteComponent :=
  ((left ++ g :: right).filter pending).map SqliteComponent.permutation

/-- For any active query on a product of permutation groups, suppose
the disjoint read branch declines and the selected point plan skips
the entire prefix before classifying a group with a key. For all
bindings, clocks, indices and budgets with successful enumeration,
{name}`RowCandidate.search` returns the concatenated replies from
{name}`RowSearch.concrete` applied to {name}`SqliteSystem.recordedCall`
on each listed witness, with the same arguments and the components
of {name}`RowGroup.afterProbe` for that prefix, suffix and probe group.
Refusal or another branch imposes no
condition. Proof sketch: unfold dispatch and identify the position of
the first classified group, then simplify list replacement there. -/
theorem RowCandidate.search_product_replies (s : SqliteSystem) (left right : List RowGroup)
    (g : RowGroup) {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q nested read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q nested)
    (touch : ((p.livePlan h).queryFootprint id h).avoids (left ++ g :: right) = false)
    (selected : (p.livePlan h).pointRead? id h s (left ++ g :: right) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes)) :
    let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
    let c := RowCandidate.mk s ((left ++ g :: right).map SqliteComponent.permutation)
    (c.search id key ctx clock index sql params budget).replies =
      probes.flatMap (fun x => (RowSearch.concrete (step x.1) (x.2.afterProbe left right)).replies) := by
  simp only [search, active, query, freeProjection, Bool.false_or]
  erw [(unpack (left ++ g :: right)).2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [(unpack (left ++ g :: right)).1]
  simp [touch, pointSearch, selected, first_selected left right g id h read params k skip keyed,
    query, ok, List.flatMap_map, RowGroup.afterProbe]

/-- For every active query, well-formed permutation product and
stable factors, suppose disjoint dispatch declines, the point plan
selects a group after an unclassified prefix and enumeration succeeds.
For each probe, suppose the ordinary step yields one reply and successor
with no extra or gap executions, the retained product is well-formed
there and every realized patch commutes with the call. For every
answer and target, {name}`RowCandidate.search` then satisfies
{name}`RowSearch.Represents` exactly when a represented input reports
that pair under {name}`SqliteSystem.recordedCall`. Refusal, a failed
premise or a different dispatch branch imposes no condition.

Proof sketch: identify the first match, partition the represented
systems and transfer each probe through its own retained components. -/
theorem RowCandidate.search_product_exact (s : SqliteSystem) (left right : List RowGroup)
    (g : RowGroup) {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q nested read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q nested)
    (touch : ((p.livePlan h).queryFootprint id h).avoids (left ++ g :: right) = false)
    (selected : (p.livePlan h).pointRead? id h s (left ++ g :: right) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes))
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    (transfer : ∀ x ∈ probes, ∃ reply t,
      x.1.recordedCall id key ctx clock index sql params = (.continued reply t [], []) ∧
      WellFormed (x.2.afterProbe left right) t ∧
      ∀ a, Realizes (x.2.afterProbe left right) a →
        (install (lookup a) x.1).recordedCall id key ctx clock index sql params =
          (.continued reply (install (lookup a) t) [], []))
    (answer : Output) (next : SqliteSystem) :
    let cs := (left ++ g :: right).map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
  apply RowSearch.probe_union ⟨s, (left ++ g :: right).map SqliteComponent.permutation⟩
    (RowGroup.afterProbe left right) (RowGroup.countProbes_pending_product wf stable ok) step _
    (search_product_replies s left right g active query touch selected clock index params budget
      skip keyed ok)
  intro x hit o t
  obtain ⟨_, _, done, kept, commute⟩ := transfer x hit
  have before := (RowGroup.countProbes_pending_wellFormed wf stable ok hit).1
  apply RowSearch.read_product (step := step) done (fun _ => rebuild_exists before)
    (fun _ => rebuild_exists kept)
  intro a real u v first second
  exact viaRebuild (step := step) done (commute a real) first second

end Belay.Sqlite.Model
