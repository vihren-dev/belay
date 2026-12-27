module

public import Belay.Sqlite.Model.Execution.Dispatch.ProbeSqlLaws
public import Belay.Sqlite.Model.Execution.Dispatch.InsertProbeLaws
public import Belay.Sqlite.Model.Execution.Dispatch.WriteSessionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ProbeProductLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowReads
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import Belay.Sqlite.Model.Query

public section

set_option doc.verso true

/-! A keyed INSERT SELECT consumes the same rows after each residual assignment. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- Distinct natural projections of rowids suffice to bound the number
of matches of any signed key by one. Proof sketch: a matching head
excludes that projection from the suffix. Otherwise use induction. -/
private theorem short_key (xs : List Row) (k : Int)
    (distinct : (xs.map (fun r => r.rowid.toNat)).Nodup) :
    (ReadRequirement.atKey k xs).length ≤ 1 := by
  unfold ReadRequirement.atKey
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases key : x.rowid = k
    · have miss : xs.filter (fun r => r.rowid == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y member
        simp
        intro eq
        exact distinct.1 (List.mem_map.mpr ⟨y, member, by rw [eq, key]⟩)
      simp [key, miss]
    · simpa [key] using ih distinct.2

/-- For an active rule-free INSERT SELECT on a well-formed permutation
product of stable groups, assume point dispatch skips the prefix,
selects the keyed group and successfully enumerates its probes. The
source is one unconditional inner rowid scan with no nested queries,
compound or parameterized window. Its filter recognizes the selected
slot at the given width. There is no conflict clause, returning list
or explicit conflict algorithm.

For every probe, assume the same active statement, idle transaction,
journal admission, successful focus with aligned row storage, known
clock and counters, successful scan, no global check and no private
edit. The focused or appended current operand resolves by name to a
live location of the probed group with all payloads of the tested
width. Each call continues once with no extra or gap executions,
and every pending group passes its successor witness check. Every
residual assignment misses the target and agrees across the live
MAIN, backing file and mirrored peers when a file exists.

Then {name}`RowCandidate.search` represents an output and successor
exactly when a represented input has that pair in
{name}`SystemStep.reported` for the same ordinary call. This compares
report membership only. A failed premise gives no guarantee.
Proof sketch: recover the signed key and show its matching rows
remain fixed through every residual patch. Transfer both positional
scans with the same catalog. Their identical production attempts
give the ordinary write transfer, then apply the probe union law. -/
theorem RowCandidate.search_insert_point_sql (s : SqliteSystem) (left right : List RowGroup)
    (g : RowGroup) {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {dest cells q read k count probes}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (insert : (p.livePlan h).statement = .insertSelect dest cells q [] [] none [] none)
    (selected : (p.livePlan h).pointRead? id h s (left ++ g :: right) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (skip : ∀ a ∈ left, a.readKey id h read params = none)
    (keyed : g.readKey id h read params = some (some k))
    (ok : g.countProbes s k budget = (count, some probes))
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    {pos width : Nat}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (slot : q.pointSlot params width = some k)
    (plain : q.compound = none) (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (admit : ∀ x ∈ probes, ∃ h p target first value ref db name shape a reply t,
      x.1.activeProgram id key ctx sql = some (h, p) ∧
      (p.livePlan h).statement = .insertSelect dest cells q [] [] none [] none ∧
      h.session.state.snapshot = none ∧
      SqliteSystem.journal (x.1.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
        (p.livePlan h).statement = .proceed ∧
      h.session.focus (p.livePlan h).slot = some target ∧
      target.state.database.rows.length = target.state.database.catalog.length ∧
      (p.livePlan h).checkAll = false ∧ (p.livePlan h).privateEdit = none ∧
      statementClock clock index (p.livePlan h).statement = some value ∧
      target.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none ∧
      scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok first ∧
      ((pos < target.state.database.catalog.length ∧ (ref : TableRef) = ⟨(p.livePlan h).slot, pos⟩) ∨
        ∃ i, pos = target.state.database.catalog.length + i ∧
          (p.livePlan h).inputs[i]? = some ⟨.current ref.schema, ref.position⟩) ∧
      h.session.state.database.get ref.schema = some db ∧
      db.catalog.findTable name = some (ref.position, shape) ∧
      RowLocation.mk (.live id ref.schema) name ∈ x.2.locations ∧
      ref.read h.session.state.database = some a ∧
      (∀ r ∈ a.rows, r.values.length = width) ∧
      x.1.recordedCall id key ctx clock index sql params = (.continued reply t [], []) ∧
      (∀ a ∈ (left ++ x.2 :: right).filter RowGroup.pending,
        (a.assignment.replaceWitness a.assignment a.locations t).isSome) ∧
      ∀ patch, Realizes (x.2.afterProbe left right) patch →
        let f := lookup patch
        (∀ obj, target.state.database.catalog[dest]? = some obj →
          f (.live id (p.livePlan h).slot) obj.name = none) ∧
        ∀ file, h.file = some file → ∀ d,
          database f (.live id .main) d = database f (.file file) d ∧ Mirrors f x.1 id file d)
    (answer : Output) (next : SqliteSystem) :
    let cs := (left ++ g :: right).map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  apply search_insert_exact s left right g active insert selected clock index params budget
    skip keyed ok wf stable
  intro x hit
  obtain ⟨handle, program, target, first, value, ref, db, name, shape, a, reply, t,
    current, statement, idle, access, focus, aligned, localOnly, edit, time, counts, scan,
    operand, schema, named, member, table, wide, done, checks, frame⟩ := admit x hit
  refine ⟨reply, t, done, checks, ?_⟩
  intro patch real
  have good := ((RowGroup.wf_iff ..).mp wf).2 g (by simp) |>.1
  obtain ⟨signed, recognized, rfl⟩ := Option.map_eq_some_iff.mp slot
  obtain ⟨valid, _⟩ := RowGroup.countProbes_member good ok hit
  have short := short_key x.2.assignment.witness signed
    (by simpa [Function.comp_def] using valid.distinct (RowAssignment.witness_realizes valid))
  obtain ⟨start, stable'⟩ := RowGroup.rebased wf stable ok hit
  obtain ⟨one, b, found, width', same⟩ := TableRef.afterProbe_key current start stable' schema
    named member table wide short (fun _ perm => RowGroup.countProbes_atKey good ok hit perm) real
  let f := lookup patch
  obtain ⟨other, second, base, mapped⟩ :=
    (program.livePlan handle).point_frames f id focus aligned scan operand
  have reads := q.point_insertReads params first other src recognized plain limit offset
    (base.trans table) (mapped.trans found) wide width' one same
  have cat : first.catalog = other.catalog := by
    refine scanFrame_catalog ?_ ?_ scan second
    · intro slot u hit
      exact ⟨database f (.live id slot) u, by simp only [onConnection, get_schemas, hit]; rfl, rfl⟩
    · rfl
  obtain ⟨miss, mirrors⟩ := frame patch real
  rw [SqliteSystem.recordedCall_insertSelect_install f current clock index params idle access focus
    localOnly edit statement miss time counts scan second cat.symm reads mirrors, done]
  rfl

end Belay.Sqlite.Model
