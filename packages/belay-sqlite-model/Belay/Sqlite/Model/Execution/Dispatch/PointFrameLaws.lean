module

public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Query
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics

public section

set_option doc.verso true

/-! Transfer ordinary SELECT execution across changes to unselected rowids.
The full source rows can differ even when the run and its output agree. -/

namespace Belay.Sqlite.Model

/-- For any database, two optional runs with equal second projections
give equal {name}`queryEffect` results. For example, two missing runs
both keep the database. Proof sketch: only the run determines the error. -/
private theorem queryEffect_of_runs (db : Database)
    {a b : Option (Resolved.SourceRows × Resolved.QueryRun)}
    (same : a.map Prod.snd = b.map Prod.snd) : queryEffect db a = queryEffect db b := by
  rcases a with _ | ⟨_, x⟩ <;> rcases b with _ | ⟨_, y⟩ <;> simp at same
  · rfl
  · subst y
    rfl

variable (q : Resolved.Query) (first second : Database) (s : SqlState)
    (value : Int) (params : List Value) {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter (Resolved.statementContext value
      (s.counters.view (Resolved.Statement.query q []).counterReads) params first [] none) width k)
    (plain : q.compound = none) (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (other : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k))

include src probe plain limit offset left right wide other short equal

/-- For every query with one unconditional inner rowid source, no
subqueries, no compound and no window parameters, fix a state, clock,
parameters and companion images. Suppose {name}`Resolved.Query.PointFilter`
selects a key in the statement context, both scan frames contain the
source table, each payload has the tested width, and the same zero or
one rows match the key. Then {name}`SqlState.statementRun` with no
initial image gives identical results on both frames. For example,
changing rows at other keys preserves readiness. Multiple matches or
other failed premises give no guarantee.
Proof sketch: an empty subquery list selects ordinary block dispatch.
Use {name}`Resolved.Query.point_observations` for readiness and the
run projection, which determines the query effect. -/
theorem SqlState.query_point (images : Option (Schemas Database)) :
    s.statementRun value params (.query q []) none first images =
      s.statementRun value params (.query q []) none second images := by
  obtain ⟨runs, ready, _, _⟩ := q.point_observations value _ params first second
    src probe plain limit offset left right wide other short equal
  simp only [SqlState.statementRun, runStatement,
    Resolved.Query.nestedAnswer_nil _ _ _ _ _ (Resolved.statementContext_aggregates ..),
    dispatchedEffect, queryEffect_of_runs s.database runs, ready]

/-- For every query with one unconditional inner rowid source, no
subqueries, no compound and no window parameters, fix a state, clock,
parameters, run and transition. Suppose {name}`Resolved.Query.PointFilter`
selects a key in the statement context with no initial image, both frames contain the source
table, all payloads have the tested width, and the same zero or one rows
match the key. Substituting either frame as the state database gives
the same {name}`Output.ofStep`. For example, the
two frames can both lack the key. Multiple matches or other failed
premises give no guarantee.
Proof sketch: a halted transition preserves its error. For a successful
transition, {name}`Resolved.Query.point_observations` gives the same
permitted ranking and the same list of possible results. -/
theorem Output.query_point (run : StatementRun) (tr : SqlTransition) :
    Output.ofStep value params (.query q []) {s with database := first} run tr =
    Output.ofStep value params (.query q []) {s with database := second} run tr := by
  obtain ⟨_, _, possible, permitted⟩ := q.point_observations value _ params first second
    src probe plain limit offset left right wide other short equal
  cases tr <;> simp only [Output.ofStep, possibleOutput, permitted, possible]

end Belay.Sqlite.Model
