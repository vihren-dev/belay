module

public import Belay.Sqlite.Model.Execution.Dispatch.MultiSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.MultiSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FiniteTransfer
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import Belay.Sqlite.Model.Execution.Dispatch.ContinueLaws

public section

set_option doc.verso true

/-! Exact dispatch through a keyed INSERT SELECT on a permutation product. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- An identity loop that always yields the starting state on the
given list returns that state. Proof sketch: each head yields and
leaves the induction hypothesis available for the tail. -/
private theorem all_yield {α β : Type} (xs : List α) (z : β)
    (f : α → β → Id (ForInStep β))
    (ok : ∀ x ∈ xs, f x z = pure (.yield z)) :
    forIn xs z f = pure z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, ok x (by simp)]
    exact ih fun y mem => ok y (by simp [mem])

/-- The finite-layout branch declines every nonempty permutation
product. Proof sketch: the first group has no finite location list,
regardless of the connection and slot checks. -/
private theorem finite_permutations (s : SqliteSystem) (gs : List RowGroup)
    (nonempty : gs ≠ []) (id : Int) (h : SqliteHandle) (plan : SchemaPlan)
    (budget : Nat) (step : SqliteSystem → SystemStep × List SystemExecution) :
    finiteStep ⟨s, gs.map SqliteComponent.permutation⟩ id h plan budget step = none := by
  cases gs with
  | nil => contradiction
  | cons g gs =>
    simp only [finiteStep, List.map_cons]
    split <;> try rfl
    simp only [guard]
    split <;> rfl

/-- Suppose an active INSERT SELECT on a permutation product selects
a point plan, skips the entire prefix and successfully enumerates
the next keyed group. Each probe must continue with one reply and
successor, no extra or gap executions, and pass the witness check
there for every pending group. Then {name}`RowCandidate.search`
returns exactly the concatenation of the concrete replies for those
probes in order, each retaining {name}`RowGroup.afterProbe`. Refusal
or another branch gives no guarantee.

Proof sketch: the finite branch declines any permutation and a write
has no disjoint read footprint. Identify the selected position, then
show that both loops over probes and retained components finish
without falling back. -/
theorem RowCandidate.search_insert_replies (s : SqliteSystem) (left right : List RowGroup)
    (g : RowGroup) {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {target cells q clauses returning algorithm nested rules read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (insert : (p.livePlan h).statement = .insertSelect target cells q clauses returning algorithm nested rules)
    (selected : (p.livePlan h).pointRead? id h s (left ++ g :: right) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes))
    (pass : ∀ x ∈ probes, ∃ reply t,
      x.1.recordedCall id key ctx clock index sql params = (.continued reply t [], []) ∧
      ∀ a ∈ (left ++ x.2 :: right).filter RowGroup.pending,
        (a.assignment.replaceWitness a.assignment a.locations t).isSome) :
    let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
    let c := RowCandidate.mk s ((left ++ g :: right).map SqliteComponent.permutation)
    (c.search id key ctx clock index sql params budget).replies =
      probes.flatMap (fun x => (RowSearch.concrete (step x.1) (x.2.afterProbe left right)).replies) := by
  have touch : ((p.livePlan h).queryFootprint id h).avoids (left ++ g :: right) = false := by
    simp [SchemaPlan.queryFootprint, insert, Footprint.avoids]
  have ne : left ++ g :: right ≠ [] := by simp
  simp only [search, active, insert, freeProjection, Bool.true_or, ↓reduceIte,
    finite_permutations s _ ne]
  erw [(unpack (left ++ g :: right)).1]
  simp only [List.isEmpty_eq_false_iff.mpr ne, Bool.false_or, touch, pointSearch,
    selected, first_selected left right g id h read params k skip keyed, insert, ok,
    Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  erw [all_yield _ _ _ ?_]
  · simp [RowGroup.afterProbe, List.flatMap_map]
  intro r hit
  obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hit
  obtain ⟨reply, t, done, keep⟩ := pass x mem
  simp [RowSearch.concrete, done, SystemStep.executions]
  erw [all_yield _ _ _ ?_]
  · rfl
  intro c hc
  rw [← List.map_append, ← List.filter_append] at hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  simp [Option.ne_none_iff_isSome.mpr (keep a ha)]

/-- For applying a singleton transport law only, normalize a sole
reported execution into a continued execution. This leaves every
reported list intact, including a witness under a coverage gap. -/
private def normalizeReport (r : SystemStep × List SystemExecution) :
    SystemStep × List SystemExecution :=
  match SystemStep.reported r with
  | [x] => (.continued x.output x.next [], [])
  | _ => r

/-- Normalizing a singleton report preserves the entire reported
list in all cases. Proof sketch: only a singleton changes form. -/
private theorem reported_normalize (r : SystemStep × List SystemExecution) :
    SystemStep.reported (normalizeReport r) = SystemStep.reported r := by
  unfold normalizeReport
  split
  · rename_i x hit
    rw [hit]
    rfl
  · rfl

/-- For a continued singleton base step whose component product is
well-formed at both ends, let every realized patch give the singleton
report obtained by installing that patch on the successor. Then the
concrete search on the base represents precisely the reported pairs
of all represented inputs. This compares reports only, without
claiming that a patched step has no gap.
Proof sketch: normalize singleton reports to apply
{name}`RowSearch.read_product` and erase normalization from the report. -/
theorem RowSearch.reported_product {s t : SqliteSystem} {cs : List SqliteComponent}
    {reply : Output} {step : SqliteSystem → SystemStep × List SystemExecution}
    (done : step s = (.continued reply t [], []))
    (before : WellFormed cs s) (after : WellFormed cs t)
    (commute : ∀ a, Realizes cs a →
      SystemStep.reported (step (install (lookup a) s)) = [⟨reply, install (lookup a) t⟩])
    (out : Output) (next : SqliteSystem) :
    (concrete (step s) cs).Represents out next ↔
      ∃ u, RowCandidate.representation.γ ⟨s, cs⟩ u ∧
        SystemExecution.mk out next ∈ SystemStep.reported (step u) := by
  let normalized := fun u => normalizeReport (step u)
  have base : normalized s = (.continued reply t [], []) := by
    unfold normalized
    rw [done]
    rfl
  have result := read_product (step := normalized) base (fun _ => rebuild_exists before)
    (fun _ => rebuild_exists after) (by
      intro a real u v start finish
      apply viaRebuild base _ start finish
      unfold normalized normalizeReport
      rw [commute a real]) out next
  rw [base] at result
  rw [done]
  simpa only [normalized, reported_normalize] using result

/-- For an active INSERT SELECT on a well-formed permutation product
of stable groups, assume point classification skips the prefix, finds
the given keyed group, and enumerates its probes. For each probe the
ordinary call must continue with one reply and successor, no additional
executions and no gap executions. All pending groups must pass the
witness check on that successor. For every realized residual patch the
ordinary call on the patched input must report exactly that reply and
the patched successor. Then for every answer and target,
{name}`RowCandidate.search` represents the pair exactly when some
represented input reports it. This compares {name}`SystemStep.reported`
membership only. It imposes no claim about coverage gaps on patched
calls or the result of dispatch when a premise fails.

Proof sketch: identify the concrete replies, partition the represented
inputs across the probes and transfer each probe through its retained
product. The witness checks preserve well-formedness there. -/
theorem RowCandidate.search_insert_exact (s : SqliteSystem) (left right : List RowGroup)
    (g : RowGroup) {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {target cells q clauses returning algorithm nested rules read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (insert : (p.livePlan h).statement = .insertSelect target cells q clauses returning algorithm nested rules)
    (selected : (p.livePlan h).pointRead? id h s (left ++ g :: right) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes))
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    (transfer : ∀ x ∈ probes, ∃ reply t,
      x.1.recordedCall id key ctx clock index sql params = (.continued reply t [], []) ∧
      (∀ a ∈ (left ++ x.2 :: right).filter RowGroup.pending,
        (a.assignment.replaceWitness a.assignment a.locations t).isSome) ∧
      ∀ a, Realizes (x.2.afterProbe left right) a →
        SystemStep.reported ((install (lookup a) x.1).recordedCall id key ctx clock index sql params) =
          [⟨reply, install (lookup a) t⟩])
    (answer : Output) (next : SqliteSystem) :
    let cs := (left ++ g :: right).map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
  apply RowSearch.probe_union ⟨s, (left ++ g :: right).map SqliteComponent.permutation⟩
    (RowGroup.afterProbe left right) (RowGroup.countProbes_pending_product wf stable ok) step _
    (search_insert_replies s left right g active insert selected clock index params budget
      skip keyed ok (by
        intro x hit
        obtain ⟨reply, t, done, checks, _⟩ := transfer x hit
        exact ⟨reply, t, done, checks⟩))
  intro x hit o t
  obtain ⟨_, _, done, checks, commute⟩ := transfer x hit
  have before := (RowGroup.countProbes_pending_wellFormed wf stable ok hit).1
  have kept := before.continue_groups (unpack _).1 (List.all_eq_true.mpr checks)
  exact RowSearch.reported_product (step := step) done before kept commute o t

end Belay.Sqlite.Model
