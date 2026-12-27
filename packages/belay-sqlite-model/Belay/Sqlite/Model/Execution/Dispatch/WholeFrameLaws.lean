module

public import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Execution.Dispatch.WholePayloadLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PointTransferLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import Belay.Sqlite.Model.Forms
import all Belay.Sqlite.Model.Execution.Dispatch.ReadSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.RowReads
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics

public section

set_option doc.verso true

/-! A complete projection or count can retain the original product. -/

namespace Belay.Sqlite.Model

/-- Two optional runs with equal termination flags have equal effects
on every database. Proof sketch: each error test uses one flag. -/
private theorem queryEffect_of_flags (db : Database)
    {a b : Option (Resolved.SourceRows × Resolved.QueryRun)}
    (same : a.map (fun r => r.2.flags) = b.map (fun r => r.2.flags)) :
    queryEffect db a = queryEffect db b := by
  rcases a with _ | ⟨_, x⟩ <;> rcases b with _ | ⟨_, y⟩ <;>
    simp [Resolved.QueryRun.flags] at same
  · rfl
  · simp [queryEffect, same.1, same.2.1, same.2.2]

section
variable (q : Resolved.Query) (first second : Database) (s : SqlState)
    (value : Int) (params : List Value) {pos : Nat} {a b : Table}
    (src : q.sources = [Resolved.QuerySource.first pos])
    (whole : q.Whole)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (perm : (a.rows.map Row.values).Perm (b.rows.map Row.values))

include src whole left right perm

/-- For every whole query on one unconditional inner table and no
subqueries, assume both frame lookups succeed and the payload lists
are permutations. At any state, time, parameters and companion images,
{name}`SqlState.statementRun` without an initial image gives identical
results on those frames. No claim follows for different payload bags.
Proof sketch: {name}`Resolved.Query.Whole.observations` fixes the effect
and the readiness decision. -/
theorem SqlState.query_whole (images : Option (Schemas Database)) :
    s.statementRun value params (.query q []) none first images =
      s.statementRun value params (.query q []) none second images := by
  obtain ⟨runs, ready, _, _⟩ := whole.observations value (s.counters.view (Resolved.Statement.query q []).counterReads) params first second src left right perm
  simp only [SqlState.statementRun, runStatement,
    Resolved.Query.nestedAnswer_nil _ _ _ _ _ (Resolved.statementContext_aggregates ..),
    dispatchedEffect, queryEffect_of_flags s.database runs, ready]

/-- For every whole query on one unconditional inner table without
subqueries, assume both frame lookups succeed and the payload lists
are permutations. For all states, clocks, parameters, runs and
transitions, substituting either frame gives the same {name}`Output.ofStep`.
No conclusion follows for different bags. Proof sketch: errors agree
directly. The success case uses the same rankings and permitted sample. -/
theorem Output.query_whole (run : StatementRun) (tr : SqlTransition) :
    Output.ofStep value params (.query q []) {s with database := first} run tr =
    Output.ofStep value params (.query q []) {s with database := second} run tr := by
  obtain ⟨_, _, possible, permitted⟩ := whole.observations value (s.counters.view (Resolved.Statement.query q []).counterReads) params first second src left right perm
  cases tr <;> simp only [Output.ofStep, possibleOutput, permitted, possible]

end

/-- For any handle and row group, a successful keyless classification
of a single unconditional inner table read without nested queries gives
a whole query if an aggregate has no extra calls beyond the count.
Other source shapes or calls give no conclusion. Proof sketch: the
window and distinct checks yield the shared fields. The final choice
accepts a projection or a single count. -/
theorem RowGroup.readKey_whole (g : RowGroup) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (params : List Value) {q pos}
    (query : plan.statement = .query q [])
    (src : q.sources = [Resolved.QuerySource.first pos])
    (counts : q.aggregate = true → q.aggregates = [] ∨ q.aggregates = [.countRows])
    (ok : g.readKey id h plan params = some none) : q.Whole := by
  simp [readKey, query, src, Resolved.QuerySource.first_eq, guard] at ok
  split at ok
  · rename_i fields
    split at ok
    · rename_i shape
      grind [Resolved.Query.Whole]
    · contradiction
  · contradiction

open LayoutAssignment

/-- For any installation on a single unconditional inner table whole
read without nested queries, global checks or private edits, assume
successful focus and scans, available time and counters, valid slots
and a ready original run. If both frames contain the table with the
same bag of payloads, {name}`SchemaPlan.observations` keeps each reply
or refusal and installs the same changes on every successor. A failed
premise gives no conclusion.

Proof sketch: the execution and output frame laws supply both
equalities required for ordinary read publication. -/
theorem SchemaPlan.observations_install_whole (p : SchemaPlan) (f : Lookup) (id : Int)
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
    {pos : Nat} {a b : Table} (src : q.sources = [Resolved.QuerySource.first pos])
    (whole : q.Whole)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (perm : (a.rows.map Row.values).Perm (b.rows.map Row.values))
    (ready : (target.state.statementRun value params (.query q []) none first
      (some c.state.database)).ready = true)
    (noEdit : p.privateEdit = none) (valid : c.state.database.ValidSlots) :
    p.observations (onConnection f id c) profile clock index params =
      (p.observations c profile clock index params).map (fun xs =>
        xs.map fun x => x.map fun pair => (pair.1, onConnection f id pair.2)) := by
  exact p.observations_install_of_frame f id c target profile clock index params q [] first
    second value focus localOnly stmt time counts scan other
    (SqlState.query_whole q first second target.state value params src whole left right perm _)
    (Output.query_whole q first second target.state value params src whole left right perm)
    ready noEdit valid

/-- For any active SELECT with a nonempty product of permutation groups,
suppose disjoint dispatch declines, the point plan succeeds, and the first
group classifies the read as keyless. For every budget the search returns
the ordinary call carrying exactly the same components. Other branches
give no conclusion. Proof sketch: recover the permutation list and reduce
the classifier at its first successful match. -/
theorem RowCandidate.search_keyless (s : SqliteSystem) (g : RowGroup) (gs : List RowGroup)
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {q nested read}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (query : (p.livePlan h).statement = .query q nested)
    (touch : ((p.livePlan h).queryFootprint id h).avoids (g :: gs) = false)
    (selected : (p.livePlan h).pointRead? id h s (g :: gs) = some read)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (keyless : g.readKey id h read params = some none) :
    let cs := (g :: gs).map SqliteComponent.permutation
    (RowCandidate.mk s cs).search id key ctx clock index sql params budget =
      RowSearch.concrete (s.recordedCall id key ctx clock index sql params) cs := by
  simp only [search, active, query, freeProjection, Bool.false_or]
  erw [(unpack (g :: gs)).2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [(unpack (g :: gs)).1]
  simp [touch, pointSearch, selected, firstPoint, keyless]

/-- For any well-formed nonempty product of permutation groups, suppose
an active query reaches the keyless branch on the first group. Require
one unconditional inner table without subqueries, no extra aggregate
calls, a ready scan on an aligned target, valid slots, known time and
counters, journal admission, local read publication, no global checks
and no private edit. The table must be a focused or appended current
operand, present in its schema at the position of its catalog name.

Assume the original call returns one complete reply and successor
without extra executions, and the product remains well formed there.
Then for every budget, answer and target, {name}`RowCandidate.search`
represents this answer and target precisely when a represented input
reports them under the same call. No conclusion follows if any premise
fails, including a busy, ended or incomplete call.

Proof sketch: dispatch preserves all groups. Transfer each scan through
the selected operand, use the whole read observation law and publish the
same reply. Apply the read product rule to both reconstructions. -/
theorem RowCandidate.search_keyless_exact (s : SqliteSystem) (g : RowGroup) (gs : List RowGroup)
    {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {q target first value out t}
    (query : (p.livePlan h).statement = .query q [])
    (touch : ((p.livePlan h).queryFootprint id h).avoids (g :: gs) = false)
    (selected : (p.livePlan h).pointRead? id h s (g :: gs) = some (p.livePlan h))
    (keyless : g.readKey id h (p.livePlan h) params = some none)
    (calls : q.aggregate = true → q.aggregates = [] ∨ q.aggregates = [.countRows])
    (access : SqliteSystem.journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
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
    {pos : Nat} {ref : TableRef} {a : Table}
    (src : q.sources = [Resolved.QuerySource.first pos])
    (operand : (pos < target.state.database.catalog.length ∧ ref = ⟨(p.livePlan h).slot, pos⟩) ∨
      ∃ i, pos = target.state.database.catalog.length + i ∧
        (p.livePlan h).inputs[i]? = some ⟨.current ref.schema, ref.position⟩)
    (left : ref.read h.session.state.database = some a)
    {db : Database} {name : Identifier} {shape : CatalogTable}
    (schema : h.session.state.database.get ref.schema = some db)
    (named : db.catalog.findTable name = some (ref.position, shape))
    (reader : h.file = none ∨ h.session.state.snapshot.isSome ∨
      h.access = .unlocked ∧ p.wanted.main ≠ .reserved)
    (done : s.recordedCall id key ctx clock index sql params = (.continued out t [], []))
    (wf : WellFormed ((g :: gs).map SqliteComponent.permutation) s)
    (kept : WellFormed ((g :: gs).map SqliteComponent.permutation) t)
    (budget : Nat) (answer : Output) (next : SqliteSystem) :
    let cs := (g :: gs).map SqliteComponent.permutation
    ((RowCandidate.mk s cs).search id key ctx clock index sql params budget).Represents answer next ↔
      ∃ u, representation.γ ⟨s, cs⟩ u ∧ SystemExecution.mk answer next ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  let step := fun u : SqliteSystem => u.recordedCall id key ctx clock index sql params
  let plan := p.livePlan h
  have whole := g.readKey_whole id h plan params query src calls keyless
  dsimp only
  rw [search_keyless s g gs active query touch selected clock index params budget keyless]
  apply RowSearch.read_product (step := step) done (fun _ => rebuild_exists wf)
    (fun _ => rebuild_exists kept)
  intro patch real u v start finish
  apply viaRebuild (step := step) done _ start finish
  let f := lookup patch
  obtain ⟨b, right, perm⟩ := TableRef.install_bag wf real active schema named left
  obtain ⟨second, other, before, after⟩ := plan.point_frames f id focus aligned scan operand
  have same := plan.observations_install_whole f id h.session target ctx.profile clock index params
    q first second value focus localOnly query time counts scan other src whole
    (before.trans left) (after.trans right) perm ready noEdit valid
  exact SqliteSystem.recordedCall_of_observations f active clock index params query access focus localOnly
    time counts scan ready noEdit valid same reader done

end Belay.Sqlite.Model
