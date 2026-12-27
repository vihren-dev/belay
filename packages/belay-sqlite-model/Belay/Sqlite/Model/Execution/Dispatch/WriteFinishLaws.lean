module

public import Belay.Sqlite.Model.Execution.Dispatch.InsertAttemptLaws

public import Belay.Sqlite.Model.Execution.Dispatch.WritePublishLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers

public section

set_option doc.verso true

/-! Relate INSERT SELECT alternatives before and after independent layout changes. -/

namespace Belay.Sqlite.Model.LayoutAssignment

variable (f : Lookup) (id : Int)

/-- For any input snapshot flag and successor, {name}`onPublished`
preserves the absence test for its snapshot, because mapping an option
does not change its presence. -/
private theorem published_isNone (had : Bool) (next : SchemaConnection) :
    (onPublished f id had next).state.snapshot.isNone = next.state.snapshot.isNone := by
  simp [onPublished]

/-- For every rule-free INSERT SELECT, success and rollback flags, and
any two initial database families, rebinding commutes with
{name}`onPublished`. Proof sketch: rebinding consults only unchanged
flags and the supplied bindings in these branches. -/
private theorem rebind_insertSelect (had : Bool) (next : SchemaConnection) (p : SchemaPlan)
    (before other : Schemas Database) (success rollback : Bool)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
    (onPublished f id had next).rebind other p.slot p.bindings stmt success rollback =
      onPublished f id had (next.rebind before p.slot p.bindings stmt success rollback) := by
  simp only [onPublished, SchemaConnection.rebind, Option.isSome_map]
  repeat' first | rfl | split

/-- Transport a completed write together with its own output, reached
database and successor. Supply the destination and incoming snapshot
flag. A rolled-back write can retain a partial local effect even when
the successor restored every slot. -/
@[expose] def onWrite (slot : SchemaId) (had : Bool) (x : SchemaExecution) : SchemaExecution :=
  { x with
    next := onPublished f id had x.next
    run := x.run.mapTarget (database f (.live id slot))
    transition := x.transition.mapImages (database f (.live id slot)) (database f (.saved id slot)) had }

/-- For every row lookup, handle, plan without a private edit or commit,
and rule-free INSERT SELECT, assume that the target and session agree on
snapshot presence and the two scan frames agree on nested queries.
For every run without companion images, finishing the transformed run
equals mapping {name}`onWrite` over the original result. In particular
the output stays paired with its successor and any error string is
preserved. The premise concerns a corresponding run and does not
establish source agreement.

Proof sketch: transfer the local transition and output, then publish
across all slots using {name}`publish_afterStep`. Handle a missing
destination and unmodeled output directly. On success rebind triggers
with unchanged success and rollback flags. -/
theorem finish_insertSelect (p : SchemaPlan) (profile : Profile) (c : SchemaConnection) (t : Connection)
    (ordinary : p.statement.commits = false) (edit : p.privateEdit = none)
    (snap : t.state.snapshot.isSome = c.state.snapshot.isSome)
    (index : Nat) (clock : Int) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query)
    (a b : Database) (nested : ∀ sub ∈ subs, Resolved.Query.Agrees b a none none sub)
    (run : StatementRun) (solo : run.images = none) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
    p.finish profile (onConnection f id c) (onFocus f id p.slot t) stmt clock index params b
        (run.mapTarget (database f (.live id p.slot))) =
      (p.finish profile c t stmt clock index params a run).map (onWrite f id p.slot c.state.snapshot.isSome) := by
  let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
  let live := database f (.live id p.slot)
  let saved := database f (.saved id p.slot)
  let tr := advanceRun index stmt t.state run
  have observed := Output.ofStep_insertSelect_advanceRun live saved index clock params target cells q
    clauses returning algorithm subs none t.state a b nested run
  have localStep : advanceRun index stmt (onFocus f id p.slot t).state (run.mapTarget live) =
      tr.mapImages live saved c.state.snapshot.isSome := by
    rw [← snap]
    exact advanceRun_mapImages live saved index stmt (by simp [stmt]) t.state run
  have noBegin := advanceRun_idle p t stmt (by simp [stmt]) index run
  rw [snap] at noBegin
  have stage := publish_afterStep f id p c t ordinary run.counts tr noBegin
  dsimp only [SchemaPlan.finish]
  dsimp only at observed stage
  rw [show (onFocus f id p.slot t).state = t.state.mapImages live saved from rfl, observed]
  rw [← show (onFocus f id p.slot t).state = t.state.mapImages live saved from rfl, localStep]
  have noCompanion (d : SchemaConnection) (r : StatementRun) (h : r.images = none) :
      d.companions r = d := by simp [SchemaConnection.companions, h]
  rw [noCompanion _ _ (show (run.mapTarget live).images = none from solo), noCompanion _ _ solo,
    show (run.mapTarget live).counts = run.counts from rfl, stage]
  simp only [edit, ite_self, SchemaConnection.installPrivate]
  generalize he : c.publish p (t.afterStep p.after run.counts tr) = result
  cases result with
  | none => split <;> rfl
  | some d =>
    simp only [Option.map_some, published_isNone, show (onConnection f id c).state.snapshot.isSome =
      c.state.snapshot.isSome by simp [onConnection]]
    rw [rebind_insertSelect f id _ d p c.state.database]
    unfold tr stmt
    generalize advanceRun index _ t.state run = transition
    split
    · rfl
    · cases transition with
      | next => rfl
      | halt o => cases o <;> rfl

/-- For every state, frame, auxiliary images and rule-free INSERT SELECT,
neither the main run nor any alternative carries companion images.
This includes an absent destination or unavailable production. Proof
sketch: inspect the production list. Without rules the key execution
is absent, and each other order populates only local fields. -/
theorem insertSelect_solo (s : SqlState) (clock : Int) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query) (a : Database)
    (images : Option (Schemas Database)) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
    let r := s.statementRun clock params stmt none a images
    ∀ x ∈ r :: r.alternatives.map StatementRun.Alternative.toRun, x.images = none := by
  simp only [SqlState.statementRun, runStatement, insertSelectRun]
  split
  · simp
  · split
    · simp
    · simp
    · simp only [insertSelectOutcome, Option.map_none, StatementRun.withKeys,
        StatementRun.Alternative.toRun, List.mem_cons, List.mem_map, Option.isNone_none,
        ↓reduceIte]
      rintro x (rfl | ⟨alt, ⟨_, _, rfl⟩, rfl⟩) <;> rfl

end Belay.Sqlite.Model.LayoutAssignment

namespace Belay.Sqlite.Model.SchemaPlan
open LayoutAssignment

/-- For every row lookup, handle ID and ready rule-free INSERT SELECT with successful local focus,
known inputs and agreement on the scan catalog and dependencies, assume
the patch misses the target, transaction presence agrees, and the plan
has no commit or private edit. The patched attempts equal the original
attempts with every successful observation transformed by {name}`onWrite` in order.
Failures stay in place. This excludes incomplete runs.

Proof sketch: recover the two attempt lists, then transport each finish
using the absence of companion images for every selected alternative. -/
theorem ready_insertSelect_install (p : SchemaPlan) (f : Lookup) (id : Int)
    (c : SchemaConnection) (target : Connection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (params : List Value)
    {pos cells q clauses returning algorithm subs first second value}
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (shape : p.statement = .insertSelect pos cells q clauses returning algorithm subs none)
    (miss : ∀ obj, target.state.database.catalog[pos]? = some obj →
      f (.live id p.slot) obj.name = none)
    (time : statementClock clock index p.statement = some value)
    (counts : target.state.counters.firstUnknown p.statement.counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot target).state.database = .ok second)
    (source : second.catalog = first.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees second first none none)
    (ready : (target.state.statementRun value params p.statement none first
      (some c.state.database)).ready = true)
    (ordinary : p.statement.commits = false) (edit : p.privateEdit = none)
    (snap : target.state.snapshot.isSome = c.state.snapshot.isSome) :
    p.attempts (onConnection f id c) profile clock index params =
      (p.attempts c profile clock index params).map
        (List.map (Except.map (onWrite f id p.slot c.state.snapshot.isSome))) := by
  obtain ⟨left, right⟩ := attempts_insertSelect p f id c target profile clock index params
    focus localOnly shape miss time counts scan other source reads ready
  rw [left, right, shape]
  simp only [Except.map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro alt member
  exact finish_insertSelect f id p profile c target ordinary edit snap index value params pos cells q
    clauses returning algorithm subs first second ((q.dependencies_iff ..).mp reads).2 alt
    (insertSelect_solo target.state value params pos cells q clauses returning algorithm subs first
      (some c.state.database) alt member)

end Belay.Sqlite.Model.SchemaPlan
