module

public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.Materialize
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The selected CTAS execution and its exact group of local effects. -/

namespace Belay.Sqlite.Model

variable {s : SqliteSystem} {id : Int} {h : SqliteHandle} {p : PreparedSql}
    {profile : Profile} {clock : Option Clock} {index : Nat} {params : List Value}
    {answer : SystemExecution} {g : RowGroup}
    {target : Connection} {pos : Nat} {name : Identifier} {shape : CatalogTable}
    {flex : List Bool} {q : Resolved.Query} {subs : List Resolved.Query}
    {value : Int} {frame : Database}

/-- For any local CTAS with known focus, clock and scan, success of
{name}`delayCopy` requires journal admission and known counters. Some
free sample materializes and finishes with a continuing transition.
The returned execution publishes that observation and the group holds
the converted sample at the exact copy locations. Failure gives no claim.
Proof sketch: unpack each successful guard and identify both return fields. -/
private theorem SqliteSystem.delayCopy_inv
    (hit : s.delayCopy id h p profile clock index params = some (answer, g))
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (localOnly : (p.livePlan h).checkAll = false)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok frame) :
    let plan := p.livePlan h
    let counts := target.state.counters.view plan.statement.counterReads
    journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone plan.statement = .proceed ∧
    target.state.counters.firstUnknown plan.statement.counterReads = none ∧
    ∃ sample db x,
      q.freeCopy (Resolved.statementContext value counts params frame subs) frame = some sample ∧
      materializeEffect target.state.database pos name shape flex sample = .ok db ∧
      plan.finish profile h.session target plan.statement value index params frame
        { effect := .ok db, ready := true } = .ok x ∧
      (x.transition matches .next _) ∧
      answer = ⟨x.output, s.publishSession id h plan p.wanted x⟩ ∧
      g = ⟨Bags.Assignment.fresh 1 (sample.rows.map (materializedValues shape.columns flex)),
        s.copyLocations id h plan.slot name⟩ := by
  rw [stmt] at time
  simp [delayCopy, stmt, SchemaPlan.program, localOnly, focus, time, scan, guard, Option.bind_eq_some_iff,
    Except.toOption] at hit
  simp only [← stmt] at hit
  obtain ⟨access, known, sample, copied, valid, x, finished, next, response, group⟩ := hit
  have proceed : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (p.livePlan h).statement = .proceed := by
    split at access <;> first | assumption | contradiction
  cases effect : materializeEffect target.state.database pos name shape flex sample with
  | error => rw [effect] at valid; contradiction
  | ok db =>
    rw [effect] at finished
    refine ⟨proceed, known, sample, db, x, copied, effect, ?_, ?_, response.symm, group.symm⟩
    · split at finished
      · cases finished; assumption
      · contradiction
    · cases eq : x.transition <;> rw [eq] at next <;> exact next

/-- For any focused CTAS, substituting a complete materialization into
ordinary execution gives the same list of effects. An unknown counter
can still prevent readiness. -/
private theorem SqlState.ctas_run (t : SqlState) (statement : Resolved.Statement)
    (stmt : statement = .createTableAs pos name shape flex q subs)
    (value : Int) (params : List Value) (frame : Database) (images : Schemas Database)
    (known : t.counters.firstUnknown statement.counterReads = none) :
    t.statementRun value params statement none frame (some images) =
      materializeRun value (t.counters.view statement.counterReads) params pos name shape flex
        q subs t.database frame := by
  subst statement
  simp [SqlState.statementRun, runStatement, known]

/-- Every execution selected by the ordinary attempt list contributes
exactly its own effect, including the primary execution. -/
private theorem StatementRun.mem_effect (run : StatementRun) (effect : Effect) :
    effect ∈ run.effects ↔ ∃ alt ∈ run :: run.alternatives.map StatementRun.Alternative.toRun,
      alt.effect = effect := by
  rw [← List.mem_map]
  simp [effects, StatementRun.Alternative.toRun, Function.comp_def]

/-- For any CTAS run, the primary execution and every listed
alternative carry default counts and no companion images.
Proof sketch: inspect the ordinary listing, including failed listings. -/
private theorem materializeRun_metadata (database : Database) (pos : Nat)
    (name : Identifier) (shape : CatalogTable) (flex : List Bool) (q : Resolved.Query)
    (subs : List Resolved.Query) (frame : Database) (value : Int) (counts : Counters)
    (params : List Value) :
    let run := materializeRun value counts params pos name shape flex q subs database frame
    ∀ x ∈ run :: run.alternatives.map StatementRun.Alternative.toRun,
      x.counts = {} ∧ x.images = none := by
  dsimp only [materializeRun]
  split <;> simp [StatementRun.Alternative.toRun]

/-- Publish the result of one admitted local attempt using the same
plan and journal requests as the ordinary call. -/
def SqliteSystem.publishCopy (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (p : PreparedSql) (x : SchemaExecution) : SystemExecution :=
  ⟨x.output, s.publishSession id h (p.livePlan h) p.wanted x⟩

/-- CTAS publication ignores the other alternatives carried by the
primary run. Only the effect matters when counts and images are the
defaults. Proof sketch: transition and output use the selected effect.
The session journal reads the successor and transition alone. -/
private theorem SqliteSystem.finish_copy (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (p : PreparedSql) (profile : Profile) (target : Connection)
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (value : Int) (index : Nat) (params : List Value) (frame : Database)
    (run : StatementRun) (counts : run.counts = {}) (images : run.images = none) :
    let plan := p.livePlan h
    let finish := plan.finish profile h.session target plan.statement value index params frame
    (finish run).map (s.publishCopy id h p) =
      (finish {effect := run.effect, ready := true}).map (s.publishCopy id h p) := by
  simp only [SchemaPlan.finish, stmt, advanceRun, counts, SchemaConnection.companions, images,
    Output.ofStep, statementOutput]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- Finish and publish a single CTAS effect, retaining any refusal.
For example, the sample uses the effect that produced its assigned rows. -/
def SqliteSystem.copyOutcome (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (p : PreparedSql) (profile : Profile) (target : Connection)
    (value : Int) (index : Nat) (params : List Value) (frame : Database) (effect : Effect) :
    Except String SystemExecution :=
  let plan := p.livePlan h
  (plan.finish profile h.session target plan.statement value index params frame
    {effect, ready := true}).map (s.publishCopy id h p)

/-- A ready CTAS with successful focus, clock and scan and known
counters runs every effect through the ordinary finish and publication
steps. A failed finish remains a refusal. Proof sketch: select the admitted
branch of the actual attempt list, then transfer each execution using
its default counts and images. -/
private theorem SqliteSystem.copy_attempts
    (s : SqliteSystem) (id : Int) (profile : Profile)
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (localOnly : (p.livePlan h).checkAll = false)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (known : target.state.counters.firstUnknown (p.livePlan h).statement.counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok frame) :
    let plan := p.livePlan h
    let run := materializeRun value (target.state.counters.view plan.statement.counterReads)
      params pos name shape flex q subs target.state.database frame
    run.ready = true →
    ∃ attempts, plan.attempts h.session profile clock index params = .ok attempts ∧
      ∀ out, out ∈ attempts.map (Except.map (s.publishCopy id h p)) ↔
        ∃ e ∈ run.effects, s.copyOutcome id h p profile target value index params frame e = out := by
  intro plan run ready
  let finish := plan.finish profile h.session target plan.statement value index params frame
  refine ⟨(run :: run.alternatives.map StatementRun.Alternative.toRun).map finish, ?_, ?_⟩
  · have eq := SqlState.ctas_run target.state plan.statement stmt value params frame
      h.session.state.database known
    change target.state.statementRun value params plan.statement none frame (some h.session.state.database) = run at eq
    unfold plan at eq ⊢
    simp [SchemaPlan.attempts, focus, SchemaPlan.program, localOnly, time, known, scan,
      Except.mapError, bind, Except.bind, pure, Except.pure, eq, ready, finish, plan]
  · have metadata := materializeRun_metadata target.state.database pos name shape flex q subs
      frame value (target.state.counters.view plan.statement.counterReads) params
    intro out
    rw [List.map_map, List.mem_map]
    constructor
    · rintro ⟨x, mem, rfl⟩
      obtain ⟨counts, images⟩ := metadata x mem
      exact ⟨x.effect, (run.mem_effect _).mpr ⟨x, mem, rfl⟩,
        (s.finish_copy id h p profile target stmt value index params frame x counts images).symm⟩
    · rintro ⟨e, mem, rfl⟩
      obtain ⟨x, hit, rfl⟩ := (run.mem_effect _).mp mem
      obtain ⟨counts, images⟩ := metadata x hit
      exact ⟨x, hit, s.finish_copy id h p profile target stmt value index params frame x counts images⟩

/-- For every successful {name}`SqliteSystem.delayCopy` on a CTAS plan
without a global check, assume the stated focus, reading and scan succeed
and the created target has no unique keys. All of these properties hold.

* The journal admits the call, and the group uses exactly the locations
  returned by {name}`SqliteSystem.copyLocations`.
* The delayed reply and successor come from the ordinary finish and
  publication of the database with the group's witness at the target.
* The ordinary plan returns an attempt list. Either its published outcomes
  are precisely the outcomes of every permutation of the group's pool,
  or its first entry is an explicit coverage gap.

A refused finish remains an error in the first case. For example, the
listing budget may cause the second case even for a successful sample.
A missing premise gives no guarantee. The result compares each layout
before the ordinary publication step, without assuming that installing
the patch commutes with publication.

Proof sketch: recover the sample and admission tests from the fast
path. Identify its physical witness and apply {name}`materializeRun_freeCopy`.
For a ready run publish every ordinary alternative. Otherwise the ordinary
dispatcher prepends the coverage gap. -/
theorem SqliteSystem.delayCopy_attempts
    (hit : s.delayCopy id h p profile clock index params = some (answer, g))
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (localOnly : (p.livePlan h).checkAll = false)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok frame)
    (free : (target.state.database.createTableWithSequence name shape).keys pos ⟨shape, []⟩ = []) :
    let plan := p.livePlan h
    let created := target.state.database.createTableWithSequence name shape
    let outcome := fun a : RowAssignment =>
      s.copyOutcome id h p profile target value index params frame (.ok (created.setRows pos a.witness))
    journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone plan.statement = .proceed ∧
    g.locations = s.copyLocations id h plan.slot name ∧
    outcome g.assignment = .ok answer ∧
    ∃ attempts, plan.attempts h.session profile clock index params = .ok attempts ∧
      ((∀ out, out ∈ attempts.map (Except.map (s.publishCopy id h p)) ↔
        ∃ vs, vs.Perm g.assignment.pool ∧ outcome {g.assignment with pool := vs} = out) ∨
       ∃ rest, attempts = .error unmodeledHere :: rest) := by
  intro plan created outcome
  obtain ⟨access, known, sample, db, x, copied, effect, finish, _, answerEq, groupEq⟩ :=
    delayCopy_inv hit stmt localOnly focus time scan
  subst g answer
  refine ⟨access, rfl, ?_, ?_⟩
  · have database := (materializeEffect_success effect).2.2.2
    rw [database] at finish
    unfold outcome copyOutcome
    simp only [materialized_witness, created, finish]
    rfl
  · rcases materializeRun_freeCopy copied free effect with ⟨ready, exactEffects⟩ | ⟨gap, _⟩
    · obtain ⟨attempts, attemptsEq, outputs⟩ := s.copy_attempts id profile stmt localOnly
        focus time known scan ready
      refine ⟨attempts, attemptsEq, .inl ?_⟩
      intro out
      rw [outputs]
      constructor
      · rintro ⟨e, mem, rfl⟩
        obtain ⟨vs, perm, rfl⟩ := (exactEffects e).mp mem
        exact ⟨vs, perm, rfl⟩
      · rintro ⟨vs, perm, rfl⟩
        exact ⟨_, (exactEffects _).mpr ⟨vs, perm, rfl⟩, rfl⟩
    · have eq := SqlState.ctas_run target.state plan.statement stmt value params frame
        h.session.state.database known
      unfold plan at eq ⊢
      simp [SchemaPlan.attempts, focus, SchemaPlan.program, localOnly, time, known, scan,
        Except.mapError, bind, Except.bind, pure, Except.pure, eq, gap]

end Belay.Sqlite.Model
