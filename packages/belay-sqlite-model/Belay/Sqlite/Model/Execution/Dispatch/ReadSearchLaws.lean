module

public import Belay.Sqlite.Model.Execution.Dispatch.ReadProductLaws
public import Belay.Sqlite.Model.Execution.Dispatch.AvoidsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ContinueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint

public section

set_option doc.verso true

/-! Connect the executable SELECT branch with the exact ordinary call. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- A collection of permutations has no finite components and
survives the dispatcher extraction unchanged. -/
private theorem unpack (gs : List RowGroup) :
    (gs.map SqliteComponent.permutation).mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some gs ∧
    (gs.map SqliteComponent.permutation).any (· matches .alternatives _) = false := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih => simp [List.mapM_cons, ih.1, ih.2]

/-- Every active query on a nonempty product of permutations with a
disjoint footprint has {name}`RowCandidate.search` equal to
{name}`RowCandidate.carryRead` with the same groups and budget and
{name}`SqliteSystem.recordedCall` with the same handle, key, context,
clock, index, SQL and parameters. This holds for every system and all
such inputs. It requires nothing for inactive programs, empty groups,
overlapping or unknown footprints or non-query plans.
Proof sketch: unfold dispatch, ruling out finite transfers, copy
creation and concrete execution before using the footprint check. -/
theorem RowCandidate.search_read (s : SqliteSystem) (gs : List RowGroup) (nonempty : gs ≠ [])
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q nested}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q nested)
    (away : ((p.livePlan h).queryFootprint id h).avoids gs = true)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat) :
    let c := RowCandidate.mk s (gs.map SqliteComponent.permutation)
    c.search id key ctx clock index sql params budget =
      c.carryRead gs budget (fun u => u.recordedCall id key ctx clock index sql params) := by
  simp only [search, active, query, freeProjection, Bool.false_or]
  erw [(unpack gs).2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [(unpack gs).1]
  simp [nonempty, away]

/-- If installation commutes with the call, the checked reconstruction
does too whenever both reconstructions succeed. An identity patch skips
installation in both systems. -/
private theorem viaRebuild {a : LayoutAssignment} {s t u v : SqliteSystem}
    {reply : Output} {step : SqliteSystem → SystemStep × List SystemExecution}
    (done : step s = (.continued reply t [], []))
    (through : step (install (lookup a) s) = (.continued reply (install (lookup a) t) [], []))
    (left : rebuild a s = some u) (right : rebuild a t = some v) :
    step u = (.continued reply v [], []) := by
  unfold rebuild at left right
  split at left <;> try contradiction
  split at right <;> try contradiction
  split at left <;> rename_i eq <;> simp [eq] at left right <;> subst u v
  · exact done
  · exact through

/-- Consider any system and nonempty list of permutation groups
satisfying {name}`LayoutAssignment.WellFormed`. For any active direct
or prepared query, assume journal admission, successful focus, aligned
row and catalog lengths, available clock and counters, successful scan,
a ready run, no private edit and {name}`Schemas.ValidSlots`. Require a
known read-only footprint with {name}`Footprint.avoids` true. The handle
has no file, has a snapshot, or is unlocked without a reserved request.

Assume {name}`SqliteSystem.recordedCall` for the supplied clock, index
and bindings continues with one reply and successor, no additional
executions and no gap executions. Each group passes its witness check
on that successor. For every budget, answer and target,
{name}`RowCandidate.search` satisfies {name}`RowSearch.Represents`
exactly when some system in {name}`RowCandidate.representation` yields
that answer and target in {name}`SystemStep.reported` for the same call.
There is no assertion on a failed premise, including busy, ended,
incomplete or multiple outcomes.

Proof sketch: dispatch reaches the checked shared branch. Each realized
patch reconstructs both systems. The footprint gives unchanged reads,
so ordinary execution commutes with reconstruction and the product
lemma proves both directions. -/
theorem RowCandidate.search_read_exact (gs : List RowGroup) (nonempty : gs ≠ [])
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {q nested target first value reads out t}
    (query : (p.livePlan h).statement = .query q nested)
    (access : SqliteSystem.journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q nested) = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (aligned : target.state.database.rows.length = target.state.database.catalog.length)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok first)
    (ready : (target.state.statementRun value params (.query q nested) none first
      (some h.session.state.database)).ready = true)
    (noEdit : (p.livePlan h).privateEdit = none) (valid : h.session.state.database.ValidSlots)
    (known : (p.livePlan h).queryFootprint id h = .known reads [])
    (reader : h.file = none ∨ h.session.state.snapshot.isSome ∨
      h.access = .unlocked ∧ p.wanted.main ≠ .reserved)
    (done : s.recordedCall id key ctx clock index sql params = (.continued out t [], []))
    (wf : WellFormed (gs.map SqliteComponent.permutation) s)
    (away : (Footprint.known reads []).avoids gs = true)
    (guarded : gs.all (fun g =>
      (g.assignment.replaceWitness g.assignment g.locations t).isSome))
    (budget : Nat) (answer : Output) (next : SqliteSystem) :
    let cs := gs.map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
  have kept := wf.continue_groups (unpack gs).1 guarded
  have pass : ((p.livePlan h).queryFootprint id h).avoids gs = true := known.symm ▸ away
  dsimp only
  rw [search_read s gs nonempty active query pass]
  have ok : (RowSearch.concrete (step s) (gs.map SqliteComponent.permutation)).replies.all
      (fun (_, c) => gs.all fun g =>
        (g.assignment.replaceWitness g.assignment g.locations c.system).isSome) = true := by
    simp [step, done, RowSearch.concrete, SystemStep.executions, guarded]
  unfold carryRead
  erw [ite_eq_left ok]
  apply RowSearch.read_product (step := step) done (fun _ => rebuild_exists wf)
    (fun _ => rebuild_exists kept)
  intro a real u v left right
  apply viaRebuild (step := step) done _ left right
  have rows := Footprint.agrees_install_of_avoids _ s (unpack gs).1 away real
  exact SqliteSystem.recordedCall_footprint _ active clock index params query access focus aligned
    time counts scan ready noEdit valid known rows reader done

end Belay.Sqlite.Model
