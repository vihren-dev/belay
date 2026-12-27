module

public import Belay.Sqlite.Model.Execution.Dispatch.PointAttemptLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadTransferLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReadTransferLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws

public section

set_option doc.verso true

/-! A point read can share its successor across a row installation.
Only its selected operand has to preserve the requested key. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- For every plan, handle ID and installation, suppose focus succeeds,
the focused database has one row list per catalog entry and scanning the
original images succeeds. Let a table reference identify the scan position
either in the focused catalog or in the appended current operands. Then
the installed scan also succeeds and both frames read that position from
the corresponding physical table, including an absent lookup. For example,
the other appended tables may change every row. An invalid position or
failed original scan gives no guarantee.
Proof sketch: installation preserves all catalogs, so the scan still
succeeds. Identify just the selected operand with {name}`scanFrame_base`
or {name}`scanFrame_input` according to its origin. -/
theorem SchemaPlan.point_frames (p : SchemaPlan) (f : Lookup) (id : Int)
    {c : SchemaConnection} {target : Connection} {first : Database} {pos : Nat} {ref : TableRef}
    (focus : c.focus p.slot = some target)
    (aligned : target.state.database.rows.length = target.state.database.catalog.length)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok first)
    (operand : (pos < target.state.database.catalog.length ∧ ref = ⟨p.slot, pos⟩) ∨
      ∃ i, pos = target.state.database.catalog.length + i ∧
        p.inputs[i]? = some ⟨.current ref.schema, ref.position⟩) :
    ∃ second, scanFrame p.inputs (onConnection f id c).state.database
        (onFocus f id p.slot target).state.database = .ok second ∧
      first.table pos = ref.read c.state.database ∧
      second.table pos = ref.read (onConnection f id c).state.database := by
  let v := (onFocus f id p.slot target).state.database
  have cat : target.state.database.catalog = v.catalog := by rfl
  have same : ∀ slot u, c.state.database.get slot = some u →
      ∃ w, (onConnection f id c).state.database.get slot = some w ∧ u.catalog = w.catalog := by
    intro slot u hit
    exact ⟨database f (.live id slot) u, by simp only [onConnection, get_schemas, hit]; rfl, rfl⟩
  obtain ⟨second, other⟩ := scanFrame_transfer same cat scan
  have len : v.rows.length = v.catalog.length := by simpa [v, onFocus, database] using aligned
  refine ⟨second, other, ?_⟩
  rcases operand with ⟨small, rfl⟩ | ⟨i, rfl, input⟩
  · have get := focus_get focus
    have next : (onConnection f id c).state.database.get p.slot = some v := by
      simp only [onConnection, get_schemas, get]
      rfl
    rw [scanFrame_base aligned scan small, scanFrame_base len other (cat ▸ small)]
    simp [TableRef.read_eq, get, next]
  · have right := scanFrame_input len other input
    rw [← cat] at right
    exact ⟨scanFrame_input aligned scan input, right⟩

/-- For every active recorded point SELECT with one unconditional inner
rowid source, require no subqueries, compound, window parameters, global
check or private edit. Suppose the journal admits it, the clock and
counters are known, focus succeeds on an aligned database, live attachment
slots are distinct, the scan succeeds and the original run is ready.
Require local publication through an absent MAIN file, an open transaction
or unlocked MAIN access without a reservation request.

Let the source identify a table in the focused catalog or an appended
current operand. Suppose {name}`Resolved.Query.PointFilter` selects a
key, both physical tables exist, all payloads have the tested width and
both tables have the same zero or one matching rows. If the original
{name}`recordedCall` returns one complete result, the installed call
returns the same reply and the installed successor, with no alternatives
or partial results. For example, other tables can change freely. Multiple
matches, an incomplete result or any failed premise give no guarantee.

Proof sketch: use {name}`SchemaPlan.point_frames` to transfer the scan
and identify its sole source. Transfer the ordinary attempt with
{name}`SchemaPlan.observations_install_point` and publish both calls
using {name}`recordedCall_of_observations`. -/
theorem SqliteSystem.recordedCall_point (f : Lookup)
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {q target first value out t}
    (query : (p.livePlan h).statement = .query q [])
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q []) = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (aligned : target.state.database.rows.length = target.state.database.catalog.length)
    (localOnly : (p.livePlan h).checkAll = false)
    (time : statementClock clock index (.query q []) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q []).counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok first)
    (ready : (target.state.statementRun value params (.query q []) none first
      (some h.session.state.database)).ready = true)
    (noEdit : (p.livePlan h).privateEdit = none) (valid : h.session.state.database.ValidSlots)
    {pos width : Nat} {ref : TableRef} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter (Resolved.statementContext value
      (target.state.counters.view (Resolved.Statement.query q []).counterReads) params first [] none) width k)
    (plain : q.compound = none) (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (operand : (pos < target.state.database.catalog.length ∧ ref = ⟨(p.livePlan h).slot, pos⟩) ∨
      ∃ i, pos = target.state.database.catalog.length + i ∧
        (p.livePlan h).inputs[i]? = some ⟨.current ref.schema, ref.position⟩)
    (left : ref.read h.session.state.database = some a)
    (right : ref.read (onConnection f id h.session).state.database = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (wide' : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k))
    (reader : h.file = none ∨ h.session.state.snapshot.isSome ∨
      h.access = .unlocked ∧ p.wanted.main ≠ .reserved)
    (done : s.recordedCall id key ctx clock index sql params = (.continued out t [], [])) :
    (install f s).recordedCall id key ctx clock index sql params =
      (.continued out (install f t) [], []) := by
  let plan := p.livePlan h
  obtain ⟨second, other, before, after⟩ := plan.point_frames f id focus aligned scan operand
  have same := plan.observations_install_point f id h.session target ctx.profile clock index params
    q first second value focus localOnly query time counts scan other src probe plain limit offset
    (before.trans left) (after.trans right) wide wide' short equal ready noEdit valid
  exact recordedCall_of_observations f active clock index params query access focus localOnly
    time counts scan ready noEdit valid same reader done

end Belay.Sqlite.Model
