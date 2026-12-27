module

public import Belay.Sqlite.Model.Execution.Dispatch.PlainAttemptsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.InsertProbeLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReadTransferLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.RowRestore
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CorrelatedPoints
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents

public section

set_option doc.verso true

/-! Share one plain UPDATE or DELETE across unchanged permutation groups. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- For every active local rule-free UPDATE or DELETE and nonempty list
of permutation groups, suppose {name}`Footprint.clears` accepts the
write footprint. For any clock, index, bindings and budget the actual
{name}`RowCandidate.search` delegates to {name}`RowCandidate.carryRead`
with those groups and the original recorded call. The successor guard
still determines whether that branch falls back.

Proof sketch: recover the permutation list. The write shape excludes
copy creation, point probes and transaction or schema movement.
Clearance suffices regardless of the older independence test. -/
theorem RowCandidate.search_plain (s : SqliteSystem) (gs : List RowGroup) (nonempty : gs ≠ [])
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {pos filter returning subs}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (localOnly : (p.livePlan h).checkAll = false)
    (write : (∃ assignments, (p.livePlan h).statement = .update pos assignments filter returning subs none) ∨
      (p.livePlan h).statement = .delete pos filter returning subs none)
    (away : ((p.livePlan h).writeFootprint id h s).clears gs = true)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat) :
    let c := RowCandidate.mk s (gs.map SqliteComponent.permutation)
    c.search id key ctx clock index sql params budget =
      c.carryRead gs budget (fun u => u.recordedCall id key ctx clock index sql params) := by
  rcases write with ⟨_, eq⟩ | eq
  all_goals
    simp only [search, active, eq, freeProjection, Bool.false_or]
    erw [(unpack gs).2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [(unpack gs).1]
    simp [nonempty, away, localOnly, eq, pointSearch, SchemaPlan.pointRead?, guard,
      RowGroup.restoreTarget, RowGroup.dropTemp, SchemaPlan.queryFootprint, Footprint.avoids]

/-- For any focused plain write, a known footprint implies a local plan
without a private edit and a destination inside the focused catalog.
Proof sketch: each rejected check would give an unknown footprint. -/
private theorem SchemaPlan.plain_local (plan : SchemaPlan)
    {s : SqliteSystem} {id : Int} {h : SqliteHandle} {t : Connection} {pos deps reads writes}
    (focus : h.session.focus plan.slot = some t)
    (shape : plan.statement.plainWrite = some (pos, deps))
    (known : plan.writeFootprint id h s = .known reads writes) :
    plan.checkAll = false ∧ plan.privateEdit = none ∧ pos < t.state.database.catalog.length := by
  simp only [writeFootprint, shape, focus_get focus, Id.run] at known
  split at known
  · contradiction
  rename_i localPlan
  split at known
  · contradiction
  rename_i inside
  simp at localPlan
  exact ⟨localPlan.1, localPlan.2, Nat.lt_of_not_ge inside⟩

/-- For every active rule-free UPDATE or DELETE on an idle handle, suppose
the journal admits the call, focus and scan succeed, the target rows
align with the catalog, and the clock and counters are known. Require
a nonempty well-formed permutation product, clearance of the write
footprint, a single complete recorded execution and every group's
witness check on that successor. For each realized assignment and
backing file, the actor's MAIN and peer images in {name}`Mirrors`
must transform every database as the file does. This last requirement
is vacuous without a file.

For any budget, output and successor, the actual search represents
that pair exactly when a represented input reports it. This compares
{name}`SystemStep.reported` pairs only. It does not assert absence of
gaps on patched inputs. Missing premises give no guarantee.

Proof sketch: clearance forces a known footprint and hence local
execution. Apply {name}`RowCandidate.search_plain` and discharge the
successor guard. Each installation commutes with the reported pairs by
{name}`SqliteSystem.recordedCall_plain_clear`. Apply
{name}`RowSearch.reported_product` at both well-formed endpoints. -/
theorem RowCandidate.search_plain_exact (gs : List RowGroup) (nonempty : gs ≠ [])
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {t pos filter returning subs first value out after}
    (idle : h.session.state.snapshot = none)
    (access : SqliteSystem.journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some t)
    (write : (∃ assignments, (p.livePlan h).statement = .update pos assignments filter returning subs none) ∨
      (p.livePlan h).statement = .delete pos filter returning subs none)
    (aligned : t.state.database.rows.length = t.state.database.catalog.length)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (counts : t.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database t.state.database = .ok first)
    (away : ((p.livePlan h).writeFootprint id h s).clears gs = true)
    (done : s.recordedCall id key ctx clock index sql params = (.continued out after [], []))
    (wf : WellFormed (gs.map SqliteComponent.permutation) s)
    (guarded : gs.all (fun g =>
      (g.assignment.replaceWitness g.assignment g.locations after).isSome))
    (agree : ∀ xs, Realizes (gs.map SqliteComponent.permutation) xs →
      ∀ file, h.file = some file → ∀ db,
        database (lookup xs) (.live id .main) db = database (lookup xs) (.file file) db ∧
          Mirrors (lookup xs) s id file db)
    (budget : Nat) (answer : Output) (next : SqliteSystem) :
    let cs := gs.map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
  have shape : (p.livePlan h).statement.plainWrite =
      some (pos, subs.flatMap fun q => q.dependencies []) := by
    rcases write with ⟨_, eq⟩ | eq <;> rw [eq] <;> rfl
  obtain ⟨reads, writes, known⟩ : ∃ reads writes, (p.livePlan h).writeFootprint id h s = .known reads writes := by
    cases eq : (p.livePlan h).writeFootprint id h s with
    | known reads writes => exact ⟨reads, writes, rfl⟩
    | wholeSystem => rw [eq] at away; contradiction
  obtain ⟨localOnly, edit, small⟩ := (p.livePlan h).plain_local focus shape known
  obtain ⟨a, stored, live⟩ := SqliteSystem.active_database active
  have kept := wf.continue_groups (unpack gs).1 guarded
  dsimp only
  rw [search_plain s gs nonempty active localOnly write away]
  rw [known] at away
  have ok : (RowSearch.concrete (step s) (gs.map SqliteComponent.permutation)).replies.all
      (fun (_, c) => gs.all fun g =>
        (g.assignment.replaceWitness g.assignment g.locations c.system).isSome) = true := by
    simp [step, done, RowSearch.concrete, SystemStep.executions, guarded]
  unfold carryRead
  erw [ite_eq_left ok]
  apply RowSearch.reported_product (step := step) done wf kept
  intro xs real
  have map := SqliteSystem.recordedCall_plain_clear active clock index params idle access focus
    localOnly edit write aligned small time counts scan stored live known (unpack gs).1 away real
    (agree xs real)
  rw [done] at map
  exact map

end Belay.Sqlite.Model
