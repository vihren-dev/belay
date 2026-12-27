module

public import Belay.Sqlite.Model.Execution.Dispatch.ReadAttemptLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PointFrameLaws

public section

set_option doc.verso true

/-! A point read can share its ordinary attempt across installations
that change only rows at other keys. -/

namespace Belay.Sqlite.Model.SchemaPlan

open LayoutAssignment

/-- For every installation, connection ID, profile, position and bindings,
take a query on one unconditional inner rowid source with no subqueries,
compound, window parameters, global check or private edit. Suppose focus
succeeds, live attachment slots are distinct, clock and counters are known,
both scans succeed, and the original run on the connection images is ready.
Assume {name}`Resolved.Query.PointFilter` selects a key in the statement
context, the source table exists in both frames, every payload has the
tested width, and both tables have the same zero or one matching rows.

Then {name}`observations` after installation preserves every reply or
refusal and maps {name}`onConnection` over the successors. For example,
the key can be absent while the tables differ at every other key.
Multiple matches or other failed premises give no guarantee.

Proof sketch: apply {name}`SqlState.query_point` and {name}`Output.query_point`
on the original target. The two frame equalities suffice for
{name}`observations_install_of_frame` to transfer the ordinary attempt. -/
theorem observations_install_point (p : SchemaPlan) (f : Lookup) (id : Int)
    (c : SchemaConnection) (target : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (q : Resolved.Query) (first second : Database) (value : Int)
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (stmt : p.statement = .query q [])
    (time : statementClock clock index (.query q []) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q []).counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot target).state.database = .ok second)
    {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter (Resolved.statementContext value
      (target.state.counters.view (Resolved.Statement.query q []).counterReads) params first [] none) width k)
    (plain : q.compound = none) (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (wide' : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k))
    (ready : (target.state.statementRun value params (.query q []) none first
      (some c.state.database)).ready = true)
    (noEdit : p.privateEdit = none) (valid : c.state.database.ValidSlots) :
    p.observations (onConnection f id c) profile clock index params =
      (p.observations c profile clock index params).map (fun xs =>
        xs.map fun x => x.map fun pair => (pair.1, onConnection f id pair.2)) := by
  exact p.observations_install_of_frame f id c target profile clock index params q [] first
    second value focus localOnly stmt time counts scan other
    (SqlState.query_point q first second target.state value params src probe plain limit offset
      left right wide wide' short equal _)
    (Output.query_point q first second target.state value params src probe plain limit offset
      left right wide wide' short equal) ready noEdit valid

end Belay.Sqlite.Model.SchemaPlan
