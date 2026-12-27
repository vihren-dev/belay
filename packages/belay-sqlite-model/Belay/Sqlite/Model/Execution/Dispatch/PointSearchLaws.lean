module

public import Belay.Sqlite.Model.Execution.Dispatch.RebaseProbeLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ContinueLaws

public section

set_option doc.verso true

/-! Relate the union of executable point probes to the original systems. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- Each pinned witness runs once and carries only an unresolved group. -/
def RowGroup.probeResult (step : SqliteSystem → SystemStep × List SystemExecution)
    (x : SqliteSystem × RowGroup) : RowSearch :=
  RowSearch.concrete (step x.1) (([x.2].filter RowGroup.pending).map SqliteComponent.permutation)

/-- For every active query on one permutation group, assume an overlapping
or unknown footprint, a successful point plan and key lookup, and a
successful probe list. Then the replies of {name}`RowCandidate.search`
are the concatenated replies of {name}`RowGroup.probeResult` on each
listed pair using the same recorded call. Other branches impose no
condition. Proof sketch: unfold dispatch and the single loop iteration. -/
theorem RowCandidate.search_point_replies (s : SqliteSystem) (g : RowGroup)
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q nested read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q nested)
    (touch : ((p.livePlan h).queryFootprint id h).avoids [g] = false)
    (selected : (p.livePlan h).pointRead? id h s [g] = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes)) :
    let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
    ((RowCandidate.mk s [.permutation g]).search id key ctx clock index sql params budget).replies =
      probes.flatMap (fun x => (RowGroup.probeResult step x).replies) := by
  simp [search, active, query, freeProjection, touch, pointSearch, selected,
    firstPoint, keyed, ok, List.flatMap_map, RowGroup.probeResult]

/-- For every candidate and list of probes, suppose the union of
the represented residual systems is exactly the original representation.
For every step function and search result, suppose the replies concatenate
the individual probe replies, and each concrete probe represents exactly
the reported pairs from its residual candidate. Then for any output and
target, {name}`RowSearch.Represents` holds exactly when some original
system reports this pair. No assertion holds on incomplete partitions
or inexact responses. Proof sketch: distribute membership across the
concatenation and apply the partition equivalence to the same input. -/
theorem RowSearch.probe_union (original : RowCandidate)
    {probes : List (SqliteSystem × RowGroup)} (keep : RowGroup → List SqliteComponent)
    (partition : ∀ u, RowCandidate.representation.γ original u ↔
      ∃ x ∈ probes, RowCandidate.representation.γ ⟨x.1, keep x.2⟩ u)
    (step : SqliteSystem → SystemStep × List SystemExecution)
    (result : RowSearch)
    (replies : result.replies = probes.flatMap (fun x => (RowSearch.concrete (step x.1) (keep x.2)).replies))
    (each : ∀ x ∈ probes, ∀ o t, (RowSearch.concrete (step x.1) (keep x.2)).Represents o t ↔
      ∃ u, RowCandidate.representation.γ
        ⟨x.1, keep x.2⟩ u ∧
        SystemExecution.mk o t ∈ SystemStep.reported (step u))
    (out : Output) (next : SqliteSystem) :
    result.Represents out next ↔
      ∃ u, RowCandidate.representation.γ original u ∧
        SystemExecution.mk out next ∈ SystemStep.reported (step u) := by
  constructor
  · rintro ⟨c, mem, represented⟩
    rw [replies, List.mem_flatMap] at mem
    obtain ⟨x, hit, inner⟩ := mem
    obtain ⟨u, covered, listed⟩ := (each x hit out next).mp ⟨c, inner, represented⟩
    exact ⟨u, (partition u).mpr ⟨x, hit, covered⟩, listed⟩
  · rintro ⟨u, covered, listed⟩
    obtain ⟨x, hit, inner⟩ := (partition u).mp covered
    obtain ⟨c, mem, represented⟩ := (each x hit out next).mpr ⟨u, inner, listed⟩
    exact ⟨c, by rw [replies]; exact List.mem_flatMap.mpr ⟨x, hit, mem⟩, represented⟩

/-- For every probe pair and step, suppose its single group is
well-formed, its step continues with one output and one successor
without extra or gap executions, and the witness check succeeds there.
For every residual permutation, assume installation commutes with
that step. Then {name}`RowGroup.probeResult` represents each pair
exactly when some input represented by the retained component reports
it. No condition is imposed on failed transfers or other outcomes.
Proof sketch: in the pending case the guard preserves well-formedness
and each choice comes from the residual pool. A determined probe
uses the empty product on both sides. -/
theorem RowGroup.probe_exact (x : SqliteSystem × RowGroup)
    (step : SqliteSystem → SystemStep × List SystemExecution)
    (wf : WellFormed [.permutation x.2] x.1)
    {reply : Output} {t : SqliteSystem}
    (done : step x.1 = (.continued reply t [], []))
    (guarded : (x.2.assignment.replaceWitness x.2.assignment x.2.locations t).isSome)
    (transfer : ∀ pool, pool.Perm x.2.assignment.pool →
      let f := lookup (x.2.layout pool)
      step (install f x.1) = (.continued reply (install f t) [], []))
    (answer : Output) (next : SqliteSystem) :
    (probeResult step x).Represents answer next ↔
      ∃ u, RowCandidate.representation.γ
        ⟨x.1, ([x.2].filter pending).map SqliteComponent.permutation⟩ u ∧
        SystemExecution.mk answer next ∈ SystemStep.reported (step u) := by
  unfold probeResult
  by_cases keep : x.2.pending = true
  · simp only [List.filter_cons, keep, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
    have kept := wf.continue_groups (groups := [x.2]) (t := t) rfl (by simpa using guarded)
    apply RowSearch.read_product done (fun _ => rebuild_exists wf)
      (fun _ => rebuild_exists kept)
    intro a real u v left right
    simp [Realizes, SqliteComponent.Permits] at real
    obtain ⟨pool, perm, rfl⟩ := real
    exact viaRebuild done (transfer pool perm) left right
  · simp only [List.filter_cons, keep, List.filter_nil]
    apply RowSearch.read_product done
    · intro a real
      simp [Realizes] at real
      subst a
      exact ⟨_, rfl⟩
    · intro a real
      simp [Realizes] at real
      subst a
      exact ⟨_, rfl⟩
    · intro a real u v left right
      simp [Realizes] at real
      subst a
      simp [rebuild] at left right
      subst u v
      exact done

/-- For every active query on a well-formed stable single group,
assume the disjoint path declines, point classification and enumeration
succeed, and each listed probe continues with one output and successor,
no extra or gap executions, a retained witness and the same call after
every residual installation. Then for every answer and target,
{name}`RowCandidate.search` satisfies {name}`RowSearch.Represents`
exactly when a represented input reports the pair under the same
{name}`SqliteSystem.recordedCall`. No guarantee follows on a failed
premise, refusal or other branch.

Proof sketch: identify the concatenated replies, use the union law
and apply the per-probe theorem with the preserved invariant. -/
theorem RowCandidate.search_point_exact (s : SqliteSystem) (g : RowGroup)
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q nested read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q nested)
    (touch : ((p.livePlan h).queryFootprint id h).avoids [g] = false)
    (selected : (p.livePlan h).pointRead? id h s [g] = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes))
    (wf : WellFormed [.permutation g] s) (stable : g.Stable s)
    (transfer : ∀ x ∈ probes, ∃ reply t,
      x.1.recordedCall id key ctx clock index sql params = (.continued reply t [], []) ∧
      (x.2.assignment.replaceWitness x.2.assignment x.2.locations t).isSome ∧
      ∀ pool, pool.Perm x.2.assignment.pool →
        let f := lookup (x.2.layout pool)
        (install f x.1).recordedCall id key ctx clock index sql params =
          (.continued reply (install f t) [], []))
    (answer : Output) (next : SqliteSystem) :
    ((RowCandidate.mk s [.permutation g]).search id key ctx clock index sql params budget).Represents
        answer next ↔
      ∃ u, representation.γ ⟨s, [.permutation g]⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
  apply RowSearch.probe_union ⟨s, [.permutation g]⟩
    (fun a => ([a].filter RowGroup.pending).map SqliteComponent.permutation)
    (RowGroup.countProbes_pending wf stable ok) step _
    (search_point_replies s g active query touch selected clock index params budget keyed ok)
  intro x hit
  obtain ⟨_, _, done, kept, commute⟩ := transfer x hit
  exact RowGroup.probe_exact x step (RowGroup.countProbes_wellFormed wf ok hit) done kept commute

end Belay.Sqlite.Model
