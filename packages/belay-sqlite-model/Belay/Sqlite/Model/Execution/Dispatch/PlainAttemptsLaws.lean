module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteAgreementLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PlainWriteLaws
public import Belay.Sqlite.Model.Execution.Dispatch.WriteSessionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.WriteIncompleteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Coverage
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! A plain UPDATE or DELETE has one attempt, even on a coverage gap.
Transport its output and reached database as one execution. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

namespace LayoutAssignment

/-- For every rule-free UPDATE or DELETE, the statement run on
any state and frame has no companion images or alternative orders.
This includes an unready run and a missing target. Proof sketch:
inspect the target lookup. Neither branch calls the row engine. -/
private theorem update_delete_solo (s : SqlState) (value : Int) (params : List Value)
    (frame : Database) (images : Option (Schemas Database))
    {pos filter returning subs} {stmt : Resolved.Statement}
    (write : (∃ assignments, stmt = .update pos assignments filter returning subs none) ∨
      stmt = .delete pos filter returning subs none) :
    let run := s.statementRun value params stmt none frame images
    run.images = none ∧ run.alternatives = [] := by
  rcases write with ⟨_, rfl⟩ | rfl <;> simp only [SqlState.statementRun, runStatement] <;>
    split <;> exact ⟨rfl, rfl⟩

/-- For every local rule-free UPDATE or DELETE without a private edit,
suppose focus, clock, counter and scan checks succeed. The installation
misses the target, and both frames agree on the target lookup and nested
queries. Then readiness agrees and both ordinary attempt lists consist
of one entry. The second entry maps the first by {name}`onWrite`, so
a failed finish keeps the same error. Lack of readiness gives exactly
the unmodeled error. No guarantee applies on a failed premise.

Proof sketch: use the common statement context to transport the run.
These statements have no partial-order fallback or companion images.
Apply {name}`finish_write` with the transported output for ready runs,
and retain the leading gap for unready ones. -/
theorem attempts_update_delete_install (f : Lookup) (id : Int) (p : SchemaPlan)
    (c : SchemaConnection) (t : Connection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (params : List Value)
    {pos filter returning subs first second value}
    (focus : c.focus p.slot = some t) (localOnly : p.checkAll = false) (edit : p.privateEdit = none)
    (write : (∃ assignments, p.statement = .update pos assignments filter returning subs none) ∨
      p.statement = .delete pos filter returning subs none)
    (miss : ∀ obj, t.state.database.catalog[pos]? = some obj → f (.live id p.slot) obj.name = none)
    (time : statementClock clock index p.statement = some value)
    (counts : t.state.counters.firstUnknown p.statement.counterReads = none)
    (scan : scanFrame p.inputs c.state.database t.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot t).state.database = .ok second)
    (same : second.table pos = first.table pos)
    (nested : ∀ q ∈ subs, Resolved.Query.Agrees second first none none q) :
    let ready := fun (d : SchemaConnection) (u : Connection) (frame : Database) =>
      (u.state.statementRun value params p.statement none frame (some d.state.database)).ready
    ready (onConnection f id c) (onFocus f id p.slot t) second = ready c t first ∧
    ∃ x, p.attempts c profile clock index params = .ok [x] ∧
      p.attempts (onConnection f id c) profile clock index params =
        .ok [x.map (onWrite f id p.slot c.state.snapshot.isSome)] ∧
      (ready c t first = false → x = .error unmodeledHere) := by
  let live := database f (.live id p.slot)
  let run := t.state.statementRun value params p.statement none first (some c.state.database)
  have mapped : (onFocus f id p.slot t).state.statementRun value params p.statement none second
      (some (onConnection f id c).state.database) = run.mapTarget live := by
    unfold run
    rcases write with ⟨assignments, stmt⟩ | stmt <;> rw [stmt]
    · exact SqlState.statementRun_update_install f (.live id p.slot) t.state
        (onFocus f id p.slot t).state pos miss rfl rfl
        value params assignments filter returning subs first second nested _ _ _ _
    · exact SqlState.statementRun_delete_install f (.live id p.slot) t.state
        (onFocus f id p.slot t).state pos miss rfl rfl
        value params filter returning subs first second nested _ _ _ _
  have focused : (onConnection f id c).focus p.slot = some (onFocus f id p.slot t) := by
    rw [focus_install, focus]; rfl
  have ordinary : p.statement.commits = false := by
    rcases write with ⟨_, stmt⟩ | stmt <;> rw [stmt] <;> rfl
  have kind : (p.statement matches .insertSelect .. | .update .. | .delete ..) = true := by
    rcases write with ⟨_, stmt⟩ | stmt <;> rw [stmt] <;> rfl
  have solo : run.images = none ∧ run.alternatives = [] :=
    update_delete_solo t.state value params first _ write
  have finish := finish_write f id p profile c t ordinary edit (focus_snapshot c p.slot t focus)
    index value params p.statement kind first second run solo.1
    (Output.ofStep_update_delete_advanceRun _ _ index value params write t.state first second same nested run)
  dsimp only
  rw [attempts_eq p _ _ profile clock index params first value focus localOnly time counts scan,
    attempts_eq p _ _ profile clock index params second value focused localOnly time counts other,
    mapped]
  change (run.mapTarget live).ready = run.ready ∧ _
  refine ⟨rfl, ?_⟩
  have mappedAlts : (run.mapTarget live).alternatives = [] := by
    simp [StatementRun.mapTarget, solo.2]
  have noRest (frame : Database) (endStep : Resolved.Statement → StatementRun.Alternative →
      Except String SchemaExecution) (target : Connection) :
      incompleteAttemptsWith frame endStep params target p.statement value = [] := by
    rcases write with ⟨_, stmt⟩ | stmt <;> rw [stmt] <;> rfl
  simp only [← show run = t.state.statementRun value params p.statement none first
    (some c.state.database) from rfl, noRest, show (run.mapTarget live).ready = run.ready from rfl,
    solo.2, mappedAlts, List.map_nil, List.map_cons]
  cases run.ready
  · exact ⟨_, rfl, rfl, fun _ => rfl⟩
  · exact ⟨_, rfl, congrArg (fun x => Except.ok [x]) finish, by simp⟩

end LayoutAssignment

/-- For any active direct or prepared rule-free UPDATE or DELETE
from an idle session, assume journal admission, local execution without
a private edit, successful focus on aligned storage, known time and
counters, and successful scans agreeing on nested query sources. The
target position must be less than the focused catalog length, and
the installation must miss that position.
If the handle has a file, its MAIN and all mirrored peers must act
as the file transformation on every database. Then the installed call
reports precisely the original outputs in order paired with each
installed successor. No conclusion follows for failed premises. This
concerns reported executions only, with no readiness requirement.

Proof sketch: alignment and the target bound let both frames recover
the focused target. Its lookup survives installation. Transfer the
singleton attempt by {name}`attempts_update_delete_install` and use
{name}`SqliteSystem.recordedCall_orders_install` to publish it. -/
theorem SqliteSystem.recordedCall_update_delete_install (f : Lookup)
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {t pos filter returning subs first second value}
    (idle : h.session.state.snapshot = none)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some t)
    (localOnly : (p.livePlan h).checkAll = false) (edit : (p.livePlan h).privateEdit = none)
    (write : (∃ assignments, (p.livePlan h).statement = .update pos assignments filter returning subs none) ∨
      (p.livePlan h).statement = .delete pos filter returning subs none)
    (aligned : t.state.database.rows.length = t.state.database.catalog.length)
    (small : pos < t.state.database.catalog.length)
    (miss : ∀ obj, t.state.database.catalog[pos]? = some obj → f (.live id (p.livePlan h).slot) obj.name = none)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (counts : t.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database t.state.database = .ok first)
    (other : scanFrame (p.livePlan h).inputs (onConnection f id h.session).state.database
      (onFocus f id (p.livePlan h).slot t).state.database = .ok second)
    (nested : ∀ q ∈ subs, Resolved.Query.Agrees second first none none q)
    (agree : ∀ file, h.file = some file → ∀ db,
      database f (.live id .main) db = database f (.file file) db ∧ Mirrors f s id file db) :
    SystemStep.reported ((install f s).recordedCall id key ctx clock index sql params) =
      (SystemStep.reported (s.recordedCall id key ctx clock index sql params)).map
        fun x => SystemExecution.mk x.output (install f x.next) := by
  let db := (onFocus f id (p.livePlan h).slot t).state.database
  have len : db.rows.length = db.catalog.length := by simpa [db, onFocus, database] using aligned
  have same : second.table pos = first.table pos := by
    rw [scanFrame_base aligned scan small, scanFrame_base len other (show pos < db.catalog.length from small)]
    exact database_table_at miss
  obtain ⟨_, entry, before, after, _⟩ := attempts_update_delete_install f id (p.livePlan h)
    h.session t ctx.profile clock index params focus localOnly edit write miss time counts scan
    other same nested
  exact recordedCall_orders_install f active clock index params idle access time before after agree

/-- For every active rule-free UPDATE or DELETE with an idle handle,
journal admission, local unedited plan, successful focus on an aligned
in-range target, known clock and counters, and successful scan, assume
the system stores a handle at the connection ID with the same live
images as the active handle. Every component must be a permutation,
and the known write footprint must clear those groups. For each realized
assignment assume that, if the handle has a file, live MAIN and all
mirrored peers act as the file transformation on every database. The
installed call reports the same ordered outputs with that assignment
installed on each successor. This includes empty reports. It does not
claim coverage of unreported executions. Failed premises give no guarantee.

Proof sketch: derive target isolation and nested agreement from the
footprint, then use {name}`SqliteSystem.recordedCall_update_delete_install`. -/
theorem SqliteSystem.recordedCall_plain_clear {xs : LayoutAssignment}
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {t pos filter returning subs first value}
    (idle : h.session.state.snapshot = none)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some t)
    (localOnly : (p.livePlan h).checkAll = false) (edit : (p.livePlan h).privateEdit = none)
    (write : (∃ assignments, (p.livePlan h).statement = .update pos assignments filter returning subs none) ∨
      (p.livePlan h).statement = .delete pos filter returning subs none)
    (aligned : t.state.database.rows.length = t.state.database.catalog.length)
    (small : pos < t.state.database.catalog.length)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (counts : t.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database t.state.database = .ok first)
    {a : SqliteHandle} {cs : List SqliteComponent} {groups : List RowGroup} {reads writes}
    (stored : s.handles.lookup id = some a)
    (live : a.session.state.database = h.session.state.database)
    (known : (p.livePlan h).writeFootprint id h s = .known reads writes)
    (onlyGroups : cs.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) = some groups)
    (away : (Footprint.known reads writes).clears groups = true) (real : Realizes cs xs)
    (agree : ∀ file, h.file = some file → ∀ db,
      database (lookup xs) (.live id .main) db = database (lookup xs) (.file file) db ∧
        Mirrors (lookup xs) s id file db) :
    let f := lookup xs
    SystemStep.reported ((install f s).recordedCall id key ctx clock index sql params) =
      (SystemStep.reported (s.recordedCall id key ctx clock index sql params)).map
        fun x => SystemExecution.mk x.output (install f x.next) := by
  have shape : (p.livePlan h).statement.plainWrite =
      some (pos, subs.flatMap fun q => q.dependencies []) := by
    rcases write with ⟨_, eq⟩ | eq <;> rw [eq] <;> rfl
  obtain ⟨miss, second, other, _, nested⟩ := (p.livePlan h).installed_write_dependencies
    stored live shape focus aligned scan known onlyGroups away real
  exact recordedCall_update_delete_install (lookup xs) active clock index params idle access
    focus localOnly edit write aligned small miss time counts scan other
    (fun q mem => (nested q mem).symm) agree

end Belay.Sqlite.Model
