import Belay.Sqlite.Claims.MigrationApplication
import Belay.Sqlite.Claims.ScopedAgreement
import Belay.Sqlite.Claims.Observations

set_option doc.verso true

/-! Full-state simulation (ADR 0017, S8). A simulation says that every paired call of two
interfaces commutes with a migration in the full execution context: the connection, the clock, the
statement index and every branch outcome. Applications built from the calls then commute with the
migration as a whole. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls Belay.Sqlite.Migration

/-- A full-state simulation of a pairing by a migration over a context predicate. For every call name
and argument it requires two facts about the old call at the contexts that satisfy the predicate and
where the migration succeeds at the original context ({name}`Migration.Domain`).

* The call commutes with the migration ({name}`Migration.CommutesAsOn`): the old call and then the
  migration have the same projected actual run and branch outcomes as the migration and then the
  new call. Both orders return the call's result and keep the complete connection, the clock and the
  statement index. The projection hides only the outputs of the migration.
* The call keeps the domain: every branch of the old call that returns a value ends at a context that
  satisfies the predicate and where the migration succeeds. This includes a branch whose outputs hold a
  modeled SQL error, because the call still returns its result. Only a branch that stops without a
  value is exempt. -/
structure Simulation {Name : Type} {signature : Signature Name} {μ : Type} (migration : Sql μ)
    (admitted : ExecutionContext → Prop) (pairing : Pairing signature) : Prop where
  /-- Each old call commutes with the migration and has its partner as the replacement. -/
  «commutes» : ∀ name argument,
    CommutesAsOn migration admitted (pairing.old.run name argument) (pairing.new.run name argument)
  /-- Each old call keeps the context in the migration domain. -/
  keepsDomain : ∀ name argument,
    (pairing.old.run name argument).ReturnsIn (Domain migration admitted) (fun _ => Domain migration admitted)

namespace Simulation

variable {Name : Type} {signature : Signature Name} {μ : Type} {migration : Sql μ}
  {admitted : ExecutionContext → Prop} {pairing : Pairing signature}

/-- For every full-state simulation and every application, the application in the old interface
commutes with the migration, with the same application in the new interface as its replacement. The
conclusion has the meaning of {name}`Simulation.commutes` for a whole program: both orders return the
application's value and keep the complete final connection, clock, statement index and every actual,
raw and concrete branch, including stopped branches. Later calls and their arguments can depend on
earlier results. Proof sketch: induction on the application. A pure application uses
{name}`Migration.commutes_pure_application`. A call uses {name}`Migration.CommutesAsOn.bind` with the
call's own commutation, the induction hypothesis for each continuation, and domain preservation. -/
theorem commutes_application (simulation : Simulation migration admitted pairing) {α : Type}
    (application : Application signature α) :
    CommutesAsOn migration admitted (application.interp pairing.old) (application.interp pairing.new) := by
  induction application with
  | pure value => exact commutes_pure_application migration value admitted
  | call name argument rest hypothesis =>
    exact CommutesAsOn.bind (simulation.commutes name argument) hypothesis (simulation.keepsDomain name argument)

/-- For every full-state simulation, every application, every database that satisfies the database
predicate and every complete environment, if the initial context satisfies the context predicate,
the application commutes fully with the migration from the fresh run. The migration must succeed on
the original database for the comparison to apply. -/
theorem commutesAs_fresh (simulation : Simulation migration admitted pairing) {α : Type}
    (application : Application signature α) (admittedDatabase : Database → Prop)
    (fresh : ∀ db, admittedDatabase db → ∀ env : Env, env.Complete → admitted (ExecutionContext.initial db env)) :
    CommutesAs migration (application.interp pairing.old) (application.interp pairing.new) admittedDatabase := by
  intro db entry env complete state
  exact simulation.commutes_application application _ ⟨fresh db entry env complete, state.2⟩

end Simulation
end Belay.Sqlite

/-! The two simulation claims of a migration (ADR 0017, S8), side by side. A full-state claim is
{name}`Belay.Sqlite.Simulation`: each paired call commutes with the migration and every complete final context is
equal. A scoped claim is {lit}`ScopedClaim`: the migration enters a relation between contexts and each
paired call agrees under that relation. The scoped claim never says that the final contexts are equal.
The surface syntax {lit}`migration simulates pairing` and
{lit}`migration simulates pairing scoped by relation` elaborate to these two. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls

/-- The scoped claim of a migration for a pairing: the migration enters the relation, and the pairing
is a scoped simulation under the relation. In order:

* the entry contract {name}`MigrationEntry`: at every admitted context where the migration succeeds
  at the original context, every returning branch of the migration reaches a context that the relation
  relates to the original context;
* the call contract {name}`ScopedSimulation`: at every pair of related contexts, each paired call
  agrees (equal results and outputs, related final contexts, matching branches in both directions).

Nothing says that the final contexts of the two sides are equal. -/
structure ScopedClaim {Name : Type} {signature : Signature Name} {μ : Type} (migration : Sql μ)
    (admitted : ExecutionContext → Prop) (related : ExecutionContext → ExecutionContext → Prop)
    (pairing : Pairing signature) : Prop where
  /-- The migration enters the relation. For every admitted context where the migration succeeds at the
  original context ({name}`Migration.Domain`), and for every branch of the migration that returns a
  value, the original context is related to the context that the quiet view reaches. A context outside
  the domain, and a branch that fails or stops, require nothing. -/
  entry : MigrationEntry migration admitted related
  /-- Each paired call agrees under the relation. For every call name, every argument and every pair of
  related contexts, the old call and its partner agree ({name}`Sql.ScopedAt`): equal actual results
  and outputs, related final contexts, and a matching branch for every branch of either side. A pair
  of contexts that the relation does not relate requires nothing. -/
  calls : ScopedSimulation related pairing

/-- For every scoped claim and every application: at every admitted context where the migration
succeeds, and at every returning migration branch, the old application from the original context
agrees with the new application from the migrated context, under the relation. This is
{name}`ScopedSimulation.migrated` for the two parts of the claim. -/
theorem ScopedClaim.application {Name : Type} {signature : Signature Name} {μ α : Type}
    {migration : Sql μ} {admitted : ExecutionContext → Prop}
    {related : ExecutionContext → ExecutionContext → Prop} {pairing : Pairing signature}
    (claim : ScopedClaim migration admitted related pairing) (application : Application signature α)
    (state : ExecutionContext) (domain : Migration.Domain migration admitted state) (run : SqlRun μ)
    (branch : migration.Branch state.clock state.index state.connection run) (value : μ)
    (returned : run.value = some value) :
    Sql.ScopedAt related (application.interp pairing.old) (application.interp pairing.new) state
      ((Sql.View.quiet migration).finish state run) :=
  claim.calls.migrated claim.entry application state domain run branch value returned

end Belay.Sqlite

/-! A full-state simulation from query calls (ADR 0017, S8). A pairing whose calls are queries that keep
the connection is a full-state simulation when each call translates weakly and meets the frame facts of
{name}`Belay.Sqlite.Migration.QueryFrames`. The weak translation alone is not enough, as the fixture
{lit}`ApplicationWeakBridges` shows. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls Belay.Sqlite.Migration

/-- For every pairing, migration and predicate: if each call translates weakly, meets the frame facts of
{name}`QueryFrames`, the clock gives one date at every index at the contexts of the predicate, and the
migration reaches one connection with one count of outputs on all its branches, then the pairing is a
full-state simulation ({name}`Simulation`). Plain words: both parts of a full-state simulation hold. At
every context where the predicate holds and the migration succeeds, each call commutes with the migration
in the full context. After every returning branch of a call from such a context, the predicate holds and
the migration succeeds again. At other contexts the conclusion requires nothing. Proof sketch: {name}`TranslatesOn.commutes_of_query` gives the commutation. The call keeps the
connection and the predicate, and a constant clock lets the migration succeed at the later index
({name}`Sql.succeedsFrom_index`). -/
theorem Simulation.ofQueries {Name : Type} {signature : Signature Name} {μ : Type} {migration : Sql μ}
    {admitted : ExecutionContext → Prop} {pairing : Pairing signature}
    (translation : ∀ name argument,
      TranslatesOn migration admitted (pairing.old.run name argument) (pairing.new.run name argument))
    (frames : ∀ name argument,
      QueryFrames migration admitted (pairing.old.run name argument) (pairing.new.run name argument))
    (constant : ∀ state, admitted state → ∀ assignment ∈ state.clock, ∀ one other, assignment one = assignment other)
    (uniform : ∀ state, Domain migration admitted state → ∀ one other,
      migration.Branch state.clock state.index state.connection one →
      migration.Branch state.clock state.index state.connection other →
        one.connection = other.connection ∧ one.outputs.length = other.outputs.length) :
    Simulation migration admitted pairing :=
  ⟨fun name argument => TranslatesOn.commutes_of_query (translation name argument) (frames name argument)
      constant uniform,
   fun name argument state domain first branch _ returned => by
    obtain ⟨keeps, -⟩ := (frames name argument).queryKeeps state domain first branch
    refine ⟨(frames name argument).admittedKept state domain first branch, ?_⟩
    show migration.SucceedsFrom state.clock (state.index + first.outputs.length) first.connection
    rw [keeps]
    exact (Sql.succeedsFrom_index migration state.clock (constant state domain.1) state.index _ state.connection).1 domain.2⟩

end Belay.Sqlite

/-! Notation for the two simulation claims of a migration (ADR 0017, S8). The forms
{lit}`M simulates P` and {lit}`M simulates P scoped by R`, each with an optional {lit}`where` guard,
elaborate to the public claims {name}`Belay.Sqlite.Simulation` and {lit}`Belay.Sqlite.ScopedClaim`. The
notation adds no meaning of its own, so a user who needs a context predicate that is not a query guard
writes the primitive. -/

namespace Belay.Sqlite

open Lean Elab Term

/-- Full-state simulation of a pairing by a migration, optionally restricted to the contexts where
a query guard holds. For example, {lit}`M simulates P where G` states
{name}`Simulation` with the context predicate {name}`Holds.inContext` of the guard. The guard
reads the real context, with its clock, counters and settings. Without a guard, every context is
admitted. Use {lit}`scoped by` when the final contexts may differ. -/
syntax:20 (name := applicationSimulates) term:21 " simulates " term:21 (" scoped " "by " term:21)?
  (" where " term:21)? : term

/-- Elaborate the simulation syntax to the public claims. Without {lit}`scoped by` the result is
{name}`Simulation`, which compares complete final contexts. With it the result is
{name}`ScopedClaim` for the given relation. The guard becomes the context predicate of the claim,
read by {name}`Holds.inContext`; query admission is checked when the term elaborates. -/
@[term_elab applicationSimulates]
def elabApplicationSimulates : TermElab := fun term expectedType => do
  let expanded ← match term with
    | `($migration simulates $pairing scoped by $relation where $guard) =>
      let guarded ← withRef guard `(by check_query)
      `(ScopedClaim (Runnable.toSql $migration) (fun context => Holds.inContext $guard context $guarded)
        $relation $pairing)
    | `($migration simulates $pairing scoped by $relation) =>
      `(ScopedClaim (Runnable.toSql $migration) (fun _ => True) $relation $pairing)
    | `($migration simulates $pairing where $guard) =>
      let guarded ← withRef guard `(by check_query)
      `(Simulation (Runnable.toSql $migration) (fun context => Holds.inContext $guard context $guarded)
        $pairing)
    | `($migration simulates $pairing) =>
      `(Simulation (Runnable.toSql $migration) (fun _ => True) $pairing)
    | _ => throwUnsupportedSyntax
  elabTerm expanded expectedType

end Belay.Sqlite
