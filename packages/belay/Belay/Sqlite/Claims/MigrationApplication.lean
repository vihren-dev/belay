import Belay.Sqlite.Claims.MigrationFrames
import Belay.Sqlite.Claims.IndexFree

set_option doc.verso true

namespace Belay.Sqlite

/-- Equal continuation projections give equal projections after the same annotated
prefix, for every recorded trace and returned value. This statement concerns only
annotations, not equivalence of the underlying programs. Proof sketch: induction
on the shared view follows each recorded output to its continuation. -/
theorem Sql.View.project_bind_congr {α β : Type} {program : Sql α} (view : View program)
    (next other : α → Sql β) (later : ∀ value, View (next value))
    (last : ∀ value, View (other value))
    (equal : ∀ value outputs, (later value).project outputs = (last value).project outputs)
    (outputs : List Output) :
    (view.bind next later).project outputs = (view.bind other last).project outputs := by
  induction view generalizing outputs with
  | pure value => exact equal value outputs
  | exec hidden views hypothesis =>
    cases outputs with
    | nil => rfl
    | cons output outputs =>
      simp only [bind, project]
      split
      · rfl
      · rw [hypothesis output outputs]

namespace Migration

/-- Moving parentheses in an application before a migration retains the full
projected observation, including stopped branches and returned values. The second
application still depends on the first result. Proof sketch: program associativity
and annotation associativity give the same projection of every branch trace. -/
theorem before_bind {μ α β : Type} (migration : Sql μ) (application : Sql α)
    (next : α → Sql β) (state : ExecutionContext) :
    (beforeView (application.bind next) migration).EquivAt
      ((Sql.View.identity application).bind (fun value => before (next value) migration)
        (fun value => beforeView (next value) migration)) state := by
  apply Sql.View.equiv_of_program_eq _ _ (Sql.bind_assoc application next _) state
  intro result _
  simp only [beforeView, Sql.View.identity, Sql.View.uniform_bind]
  exact Sql.View.project_bind_assoc _ _ _ _ _ result.outputs

/-- Moving parentheses after a migration retains the complete projected result.
The application continuation receives the same value on every branch. Proof sketch:
program and annotation associativity identify the two executions and projections. -/
theorem after_bind {μ α β : Type} (migration : Sql μ) (application : Sql α)
    (next : α → Sql β) (state : ExecutionContext) :
    ((afterView migration application).bind next (fun value => Sql.View.identity (next value))).EquivAt
      (afterView migration (application.bind next)) state := by
  apply Sql.View.equiv_of_program_eq _ _ (Sql.bind_assoc migration (fun _ => application) next) state
  intro result _
  simp only [afterView, Sql.View.identity, Sql.View.uniform_bind]
  exact Sql.View.project_bind_assoc _ _ _ _ _ result.outputs

/-- An application, quiet migration and result-dependent continuation can be grouped
on either side of the migration. Remembering the application value adds no raw step.
Proof sketch: associate both binds and reduce the pure remembered return; annotation
associativity gives the same projection, even on stopped branches. -/
theorem before_then {μ α β : Type} (migration : Sql μ) (application : Sql α)
    (next : α → Sql β) (state : ExecutionContext) :
    ((beforeView application migration).bind next (fun value => Sql.View.identity (next value))).EquivAt
      ((Sql.View.identity application).bind (fun value => after migration (next value))
        (fun value => afterView migration (next value))) state := by
  refine Sql.View.equiv_of_program_eq _ _ ?_ state ?_
  · simp only [before, after, Sql.bind_assoc, Sql.bind]
  · intro result _
    exact (Sql.View.project_bind_assoc (Sql.View.identity application)
      (fun value => migration.bind fun _ => .pure value)
      (fun value => (Sql.View.quiet migration).bind (fun _ => .pure value) (fun _ => .pure value))
      next (fun value => Sql.View.identity (next value)) result.outputs).trans
      (Sql.View.project_bind_congr (Sql.View.identity application) _ _ _ _
        (fun value outputs => Sql.View.project_bind_assoc (Sql.View.quiet migration)
          (fun _ => .pure value) (fun _ => .pure value) next
          (fun value => Sql.View.identity (next value)) outputs) result.outputs)

end Migration
end Belay.Sqlite

/-! A sufficient rule for query calls (ADR 0017, S8). A weak translation of a query call
({name}`Belay.Sqlite.Migration.TranslatesOn`) compares only the value and the visible outputs. It does not
justify a full commutation with a migration, because an ordinary query moves the statement index and
can change the connection. This module gives the facts that turn a weak translation into a full
commutation for a query that keeps the connection, under a clock that gives one date at every index.
Each fact is a premise that the caller proves for the query family at hand. -/

namespace Belay.Sqlite.Migration

open Belay.Sqlite.Model

/-- The facts about one query call, its replacement and a migration that make the weak translation of the
call a full commutation. For every context where the predicate holds and the migration succeeds
({name}`Migration.Domain`), all of these hold.

* The query keeps the connection: every branch of the query returns a value and ends at the connection where
  it started.
* The replacement keeps the connection: after any branch of the migration, every branch of the replacement
  returns a value and ends at the connection where it started.
* The query and its replacement give equally many outputs on the branches that follow each other.
* The predicate holds again after the query. -/
structure QueryFrames {μ α : Type} (migration : Sql μ) (admitted : ExecutionContext → Prop)
    (query replacement : Sql α) : Prop where
  /-- Every branch of the query returns and keeps the connection. -/
  queryKeeps : ∀ state, Domain migration admitted state → ∀ first,
    query.Branch state.clock state.index state.connection first →
      first.connection = state.connection ∧ first.value.isSome = true
  /-- After every branch of the migration, every branch of the replacement returns and keeps the connection. -/
  replacementKeeps : ∀ state, Domain migration admitted state → ∀ ran,
    migration.Branch state.clock state.index state.connection ran →
    ∀ last, replacement.Branch state.clock (state.index + ran.outputs.length) ran.connection last →
      last.connection = ran.connection ∧ last.value.isSome = true
  /-- A branch of the query and a branch of the replacement after a branch of the migration have equally
  many outputs. -/
  sameCount : ∀ state, Domain migration admitted state → ∀ first ran last,
    query.Branch state.clock state.index state.connection first →
    migration.Branch state.clock state.index state.connection ran →
    replacement.Branch state.clock (state.index + ran.outputs.length) ran.connection last →
      first.outputs.length = last.outputs.length
  /-- The predicate holds at the context after every branch of the query. -/
  admittedKept : ∀ state, Domain migration admitted state → ∀ first,
    query.Branch state.clock state.index state.connection first → admitted (state.finish first)

/-- For every migration, predicate, query and replacement: if the query translates weakly
({name}`Migration.TranslatesOn`), and the facts of {name}`QueryFrames` hold, and the clock gives one date
at every index at the contexts of the predicate, and the migration reaches one connection with one count
of outputs on all its branches, then the query commutes fully with the migration
({name}`Migration.CommutesAsOn`). Plain words: at every context where the predicate holds and the
migration succeeds, running the query and then the migration, and running the migration and then the
replacement, return the same value and visible outputs, reach the same complete connection, and take the
same number of statements, on every branch. At a context where the predicate is false, or where the
migration fails or stops at the original context, the conclusion requires nothing.
Proof sketch: {name}`Migration.TranslatesOn.commutes_of_frames` needs the later success of the migration, the
equal connections and the equal step counts. The query keeps the connection, so the migration runs from the
same connection at a later index, and a constant clock makes that run the same
({name}`Sql.branch_index_iff`, {name}`Sql.succeedsFrom_index`). Both orders end at the connection of the
migration, and their step counts are the counts of the migration and the query. -/
theorem TranslatesOn.commutes_of_query {μ α : Type} {migration : Sql μ} {query replacement : Sql α}
    {admitted : ExecutionContext → Prop}
    (translation : TranslatesOn migration admitted query replacement)
    (frames : QueryFrames migration admitted query replacement)
    (constant : ∀ state, admitted state → ∀ assignment ∈ state.clock, ∀ one other, assignment one = assignment other)
    (uniform : ∀ state, Domain migration admitted state → ∀ one other,
      migration.Branch state.clock state.index state.connection one →
      migration.Branch state.clock state.index state.connection other →
        one.connection = other.connection ∧ one.outputs.length = other.outputs.length) :
    CommutesAsOn migration admitted query replacement := by
  have indexFree : ∀ state, Domain migration admitted state → ∀ index,
      migration.SucceedsFrom state.clock index state.connection := fun state domain index =>
    (Sql.succeedsFrom_index migration state.clock (constant state domain.1) state.index index state.connection).1 domain.2
  have returnsAll : ∀ state, Domain migration admitted state → ∀ index (ran : SqlRun μ),
      migration.Branch state.clock index state.connection ran → ran.value.isSome = true :=
    fun state domain index ran branch =>
      ((Sql.succeedsFrom_iff_branches _ _ _ _).mp (indexFree state domain index) ran branch).1
  -- Every branch of the query-first order is a query branch followed by a migration branch.
  have beforeParts : ∀ state, Domain migration admitted state → ∀ one,
      (before query migration).Branch state.clock state.index state.connection one →
        ∃ first ran, query.Branch state.clock state.index state.connection first ∧
          migration.Branch state.clock (state.index + first.outputs.length) state.connection ran ∧
          one.connection = ran.connection ∧ one.outputs.length = first.outputs.length + ran.outputs.length := by
    intro state domain one branch
    obtain ⟨first, firstBranch, split⟩ := (Sql.branch_bind_iff query _ _ _ _ one).mp branch
    obtain ⟨keeps, returned⟩ := frames.queryKeeps state domain first firstBranch
    cases firstValue : first.value with
    | none => simp [firstValue] at returned
    | some value =>
      simp only [firstValue] at split
      obtain ⟨last, lastBranch, rfl⟩ := split
      obtain ⟨ran, ranBranch, split2⟩ := (Sql.branch_bind_iff migration _ _ _ _ last).mp lastBranch
      rw [keeps] at ranBranch
      cases ranValue : ran.value with
      | none => simp [ranValue] at split2; have := returnsAll state domain _ ran ranBranch; simp [ranValue] at this
      | some other =>
        simp only [ranValue] at split2
        obtain ⟨tail, tailBranch, rfl⟩ := split2
        obtain rfl := (Sql.branch_pure_iff value _ _ _ tail).mp tailBranch
        exact ⟨first, ran, firstBranch, ranBranch, by simp, by simp⟩
  have afterParts : ∀ state, Domain migration admitted state → ∀ two,
      (after migration replacement).Branch state.clock state.index state.connection two →
        ∃ ran last, migration.Branch state.clock state.index state.connection ran ∧
          replacement.Branch state.clock (state.index + ran.outputs.length) ran.connection last ∧
          two.connection = ran.connection ∧ two.outputs.length = ran.outputs.length + last.outputs.length := by
    intro state domain two branch
    obtain ⟨ran, ranBranch, split⟩ := (Sql.branch_bind_iff migration _ _ _ _ two).mp branch
    cases ranValue : ran.value with
    | none => have := returnsAll state domain _ ran ranBranch; simp [ranValue] at this
    | some other =>
      simp only [ranValue] at split
      obtain ⟨last, lastBranch, rfl⟩ := split
      obtain ⟨keeps, -⟩ := frames.replacementKeeps state domain ran ranBranch last lastBranch
      exact ⟨ran, last, ranBranch, lastBranch, keeps, by simp⟩
  refine TranslatesOn.commutes_of_frames translation ?_ ?_ ?_
  · intro state domain first branch value returned
    obtain ⟨keeps, -⟩ := frames.queryKeeps state domain first branch
    show migration.SucceedsFrom state.clock (state.index + first.outputs.length) first.connection
    rw [keeps]
    exact indexFree state domain _
  · intro state domain one two beforeBranch afterBranch _
    obtain ⟨first, ran, firstBranch, ranBranch, oneConnection, -⟩ := beforeParts state domain one beforeBranch
    obtain ⟨other, last, otherBranch, lastBranch, twoConnection, -⟩ := afterParts state domain two afterBranch
    have moved := (Sql.branch_index_iff migration state.clock (constant state domain.1) _ state.index state.connection ran).1 ranBranch
    obtain ⟨sameConnection, -⟩ := uniform state domain other ran otherBranch moved
    rw [oneConnection, twoConnection, sameConnection]
  · intro state domain one two beforeBranch afterBranch _
    obtain ⟨first, ran, firstBranch, ranBranch, -, oneLength⟩ := beforeParts state domain one beforeBranch
    obtain ⟨other, last, otherBranch, lastBranch, -, twoLength⟩ := afterParts state domain two afterBranch
    have ranBranch' : migration.Branch state.clock (state.index + first.outputs.length) state.connection ran := ranBranch
    have moved := (Sql.branch_index_iff migration state.clock (constant state domain.1) _ state.index state.connection ran).1 ranBranch'
    obtain ⟨-, sameLength⟩ := uniform state domain other ran otherBranch moved
    have count := frames.sameCount state domain first other last firstBranch otherBranch lastBranch
    omega

/-- A pure migration commutes fully with every application on any context predicate.
It adds no step, output or connection effect. Proof sketch: the before view reduces
to the application's identity view followed by its unchanged pure return. -/
theorem commutes_pure_migration {μ α : Type} (value : μ) (application : Sql α)
    (pre : ExecutionContext → Prop) : CommutesOn (.pure value) pre application := by
  intro state _
  refine Sql.View.equiv_of_program_eq _ _ ?_ state ?_
  · change application.bind Sql.pure = application
    exact (Sql.bind_pure_map application id).trans (Sql.map_id application)
  · intro result _
    exact Sql.View.project_bind_pure (Sql.View.identity application) result.outputs

/-- A pure application commutes fully with every migration, retaining its chosen
return value. This holds on every original migration-success domain. Proof sketch:
both annotated executions reduce to the same migration followed by that pure value. -/
theorem commutes_pure_application {μ α : Type} (migration : Sql μ) (value : α)
    (pre : ExecutionContext → Prop) : CommutesOn migration pre (.pure value) := by
  intro state _
  exact rfl

/-- Full commutation composes across result-dependent application binds when every
returning original application branch reaches the next pattern's domain on its raw
context. That premise includes success of the migration there; it is a sufficient
law premise, not a change to the conclusion's original success domain. Both orders
retain the continuation's value and every actual, raw and concrete branch.
Proof sketch: commute the tail at the raw reached context, then commute the prefix
with the identical replacement continuation using full bind congruence. -/
theorem CommutesAsOn.bind {μ α β : Type} {migration : Sql μ}
    {application replacement : Sql α} {next other : α → Sql β}
    {pre : ExecutionContext → Prop} {post : α → ExecutionContext → Prop}
    (prefixes : CommutesAsOn migration pre application replacement)
    (tails : ∀ value, CommutesAsOn migration (post value) (next value) (other value))
    (reaches : application.ReturnsIn (Domain migration pre) (fun value => Domain migration (post value))) :
    CommutesAsOn migration pre (application.bind next) (replacement.bind other) := by
  have moveTail := Sql.View.EquivOn.bind
    (left := Sql.View.identity application) (right := Sql.View.identity application)
    (pre := Domain migration pre) (post := fun value => Domain migration (post value))
    (next := fun value => before (next value) migration)
    (other := fun value => after migration (other value))
    (later := fun value => beforeView (next value) migration)
    (last := fun value => afterView migration (other value))
    (fun _ _ => rfl) tails reaches
  have movePrefix := Sql.View.EquivOn.bind
    (left := beforeView application migration) (right := afterView migration replacement)
    (pre := Domain migration pre) (post := fun _ _ => True)
    (next := other) (other := other)
    (later := fun value => Sql.View.identity (other value))
    (last := fun value => Sql.View.identity (other value))
    prefixes (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => True.intro)
  intro state entry
  exact (before_bind migration application next state).trans
    ((moveTail state entry).trans ((before_then migration application other state).symm.trans
      ((movePrefix state entry).trans (after_bind migration replacement other state))))

/-- Same-application commutation composes with the same raw reached-domain premise
as replacement commutation. Proof sketch: specialize {name}`CommutesAsOn.bind` to
identical programs in each position. -/
theorem CommutesOn.bind {μ α β : Type} {migration : Sql μ} {application : Sql α}
    {next : α → Sql β} {pre : ExecutionContext → Prop} {post : α → ExecutionContext → Prop}
    (prefixes : CommutesOn migration pre application)
    (tails : ∀ value, CommutesOn migration (post value) (next value))
    (reaches : application.ReturnsIn (Domain migration pre) (fun value => Domain migration (post value))) :
    CommutesOn migration pre (application.bind next) := CommutesAsOn.bind prefixes tails reaches

/-- Commutation over all supplied contexts still needs migration success at every
returning original application branch to use the tail pattern. Removing an explicit
predicate does not remove that obligation. Proof sketch: use true context predicates
in {name}`CommutesAsOn.bind`, retaining the raw reached success premise. -/
theorem CommutesAsOn.bind_unrestricted {μ α β : Type} {migration : Sql μ}
    {application replacement : Sql α} {next other : α → Sql β}
    (prefixes : CommutesAsOn migration (fun _ => True) application replacement)
    (tails : ∀ value, CommutesAsOn migration (fun _ => True) (next value) (other value))
    (reaches : application.ReturnsIn (Domain migration (fun _ => True))
      (fun _ => Domain migration (fun _ => True))) :
    CommutesAsOn migration (fun _ => True) (application.bind next) (replacement.bind other) :=
  CommutesAsOn.bind prefixes tails reaches

end Belay.Sqlite.Migration
