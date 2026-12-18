import Belay.Sqlite.Program.Application
import Belay.Sqlite.Claims.Migration

set_option doc.verso true

/-! Scoped agreement of two programs (ADR 0017, S8). Two programs that start at two related
contexts agree under a context relation when their actual runs agree and each branch of one
has a matching branch of the other. A run agrees with another run when the returned value
and the outputs are equal and the finished contexts are related. The relation names which parts
of the two contexts may differ, for example a counter that only the second program changes.
Nothing else is hidden: both programs run normally from their own clock, index and connection. -/

namespace Belay.Sqlite

/-- Two runs of programs with the same value type agree under a relation, when the first run
started at one context and the second at another. In order:

* both runs return the same optional value, so both stop or both return the same value;
* both runs have the same outputs, including a stopping output and every error;
* the contexts that the runs reach (with the raw index and the full connection) are related.

The relation is the only place where a difference of the reached contexts is allowed. -/
def RunsAgree {α : Type} (related : ExecutionContext → ExecutionContext → Prop)
    (first second : ExecutionContext) (one other : SqlRun α) : Prop :=
  one.value = other.value ∧ one.outputs = other.outputs ∧ related (first.finish one) (second.finish other)

/-- Every branch of the left program from the first context has a branch of the right program from
the second context such that the two runs agree ({name}`RunsAgree`). A branch can be an
actual, raw, concrete, errored or stopped outcome; none is skipped. The reverse direction is a
separate claim. -/
def BranchesCovered {α : Type} (related : ExecutionContext → ExecutionContext → Prop)
    (left right : Sql α) (first second : ExecutionContext) : Prop :=
  ∀ one, left.Branch first.clock first.index first.connection one →
    ∃ other, right.Branch second.clock second.index second.connection other ∧
      RunsAgree related first second one other

/-- The scoped agreement of two programs at two contexts under a relation. All of these hold.

* The actual runs agree: equal value, equal outputs and related reached contexts.
* Every branch of the left program from the first context is matched by a branch of the right
  program from the second context, with equal value, equal outputs and related reached contexts.
* Every branch of the right program is matched by a branch of the left program in the same way.

The claim says nothing about the reached contexts beyond the relation. In particular it does not
say that the reached contexts are equal. -/
structure Sql.ScopedAt {α : Type} (related : ExecutionContext → ExecutionContext → Prop)
    (left right : Sql α) (first second : ExecutionContext) : Prop where
  /-- The actual runs of the two programs agree. -/
  actual : RunsAgree related first second
    (left.runFrom first.clock first.index first.connection)
    (right.runFrom second.clock second.index second.connection)
  /-- Each branch of the left program has an agreeing branch of the right program. -/
  forward : BranchesCovered related left right first second
  /-- Each branch of the right program has an agreeing branch of the left program. The relation
  reads its arguments in the same order: the left context first. -/
  backward : BranchesCovered (fun later earlier => related earlier later) right left second first

/-- Scoped agreement at every pair of contexts that the relation relates. A pair outside the
relation requires nothing. Use a relation that holds at the start of the application and that the
programs keep. -/
def Sql.ScopedOn {α : Type} (related : ExecutionContext → ExecutionContext → Prop)
    (left right : Sql α) : Prop :=
  ∀ first second, related first second → Sql.ScopedAt related left right first second

/-- Scoped agreement is symmetric when the relation is turned around. Proof sketch: the two runs
agree in the reverse direction because the equalities are symmetric, and the forward and backward
claims change places. -/
theorem Sql.ScopedAt.flip {α : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {left right : Sql α} {first second : ExecutionContext}
    (agrees : Sql.ScopedAt related left right first second) :
    Sql.ScopedAt (fun later earlier => related earlier later) right left second first :=
  ⟨⟨agrees.actual.1.symm, agrees.actual.2.1.symm, agrees.actual.2.2⟩, agrees.backward, agrees.forward⟩

/-- A program agrees with itself under any relation that holds for the start contexts' own
finished contexts, for example the equality of the contexts. This is the case in which a program is
its own replacement. Proof sketch: every run matches itself and the contexts are the same. -/
theorem Sql.ScopedAt.refl {α : Type} (program : Sql α) (context : ExecutionContext)
    (related : ExecutionContext → ExecutionContext → Prop)
    (closed : ∀ result : SqlRun α, related (context.finish result) (context.finish result)) :
    Sql.ScopedAt related program program context context :=
  ⟨⟨rfl, rfl, closed _⟩, fun one branch => ⟨one, branch, rfl, rfl, closed one⟩,
    fun one branch => ⟨one, branch, rfl, rfl, closed one⟩⟩

/-- A pure program agrees with a pure program of the same value under every relation that holds
for the start contexts. A pure program sends nothing, so it keeps the contexts. Proof sketch: the
only branch of a pure program is its sole run, which changes neither connection nor outputs. -/
theorem Sql.ScopedOn.pure {α : Type} (related : ExecutionContext → ExecutionContext → Prop)
    (value : α) : Sql.ScopedOn related (.pure value) (.pure value) := by
  intro first second entry
  have kept : ∀ context : ExecutionContext, context.finish
      ({ outputs := [], connection := context.connection, value := some value } : SqlRun α) = context := by
    intro context; simp [ExecutionContext.finish]
  have branch : ∀ context : ExecutionContext, ∀ result : SqlRun α,
      (Sql.pure value : Sql α).Branch context.clock context.index context.connection result →
        result = { outputs := [], connection := context.connection, value := some value } := by
    intro context result b
    exact (Sql.branch_pure_iff value _ _ _ result).mp b
  have agree : RunsAgree related first second
      ({ outputs := [], connection := first.connection, value := some value } : SqlRun α)
      { outputs := [], connection := second.connection, value := some value } :=
    ⟨rfl, rfl, by rw [kept, kept]; exact entry⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [Sql.runFrom] using agree
  · intro one b
    rw [branch first one b]
    exact ⟨_, .pure value _ _ _, agree⟩
  · intro one b
    rw [branch second one b]
    exact ⟨_, .pure value _ _ _, rfl, rfl, by rw [kept, kept]; exact entry⟩

/-- A program agrees with itself under a relation, when related contexts have the same clock, the same
statement index and the same connection, and the relation keeps this after any run. Only the other
parts of the contexts, for example the earlier outputs, can differ. Proof sketch: the two runs and
all branches start from the same clock, index and connection, so they are the same runs; the finished
contexts are related by the closure premise. -/
theorem Sql.ScopedOn.same_program {α : Type} (related : ExecutionContext → ExecutionContext → Prop)
    (program : Sql α)
    (execution : ∀ first second, related first second →
      first.clock = second.clock ∧ first.index = second.index ∧ first.connection = second.connection)
    (closed : ∀ first second (result : SqlRun α), related first second →
      related (first.finish result) (second.finish result)) : Sql.ScopedOn related program program := by
  intro first second entry
  obtain ⟨clock, index, connection⟩ := execution first second entry
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [clock, index, connection]
  · rw [clock, index, connection]
  · rw [clock, index, connection]
    exact closed _ _ _ entry
  · intro one branch
    exact ⟨one, by rw [← clock, ← index, ← connection]; exact branch, rfl, rfl, closed _ _ _ entry⟩
  · intro one branch
    exact ⟨one, by rw [clock, index, connection]; exact branch, rfl, rfl, closed _ _ _ entry⟩

end Belay.Sqlite

/-! Scoped agreement across a bind (ADR 0017, S8). A prefix that agrees with its replacement under a
relation, and continuations that agree at every pair of related contexts, give agreeing binds. The
continuation can read the value that the prefix returned, so later calls can depend on earlier
results. The relation is the only link between the contexts that the prefixes reach. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- Two runs that agree, and continuations whose runs from the reached contexts agree, give runs of
the composed programs that agree. A pair of runs without a value is composed as a stopped run. Proof
sketch: split on the prefix value. Without a value both compositions keep the prefix runs. With a
value both continuations run from the finished contexts, and the finished context of the composed
run is the finished context of the continuation from the finished context of the prefix
({name}`ExecutionContext.finish_append`). -/
theorem RunsAgree.andThen {α β : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {first second : ExecutionContext} {one other : SqlRun α}
    (agree : RunsAgree related first second one other)
    {next following : α → Connection → SqlRun β}
    (tails : ∀ value, one.value = some value →
      RunsAgree related (first.finish one) (second.finish other)
        (next value one.connection) (following value other.connection)) :
    RunsAgree related first second (one.andThen next) (other.andThen following) := by
  obtain ⟨sameValue, sameOutputs, reached⟩ := agree
  unfold SqlRun.andThen
  cases returned : one.value with
  | none =>
    rw [← sameValue, returned]
    exact ⟨rfl, sameOutputs, reached⟩
  | some value =>
    rw [← sameValue, returned]
    obtain ⟨laterValue, laterOutputs, laterReached⟩ := tails value returned
    refine ⟨laterValue, by simp [sameOutputs, laterOutputs], ?_⟩
    rw [← ExecutionContext.finish_append, ← ExecutionContext.finish_append] at laterReached
    simpa [sameOutputs] using laterReached

/-- Branch coverage composes over a bind, in one direction. Assume that every branch of the left
prefix from the first context has an agreeing branch of the right prefix from the second context
({name}`BranchesCovered`), and that for every returned value and every pair of related contexts, every
branch of the left continuation has an agreeing branch of the right continuation. Then every branch of
the left bind has an agreeing branch of the right bind. The other direction is a separate use of this
theorem with the relation turned around. The contexts of the continuation are exactly the pairs that a
matched prefix branch reaches. Proof sketch: split a branch of the left bind into a prefix branch and a
continuation branch ({name}`Sql.branch_bind_iff`), match the prefix branch, and match the continuation
branch from the pair of reached contexts. A prefix branch without a value skips the continuation on
both sides. -/
theorem BranchesCovered.bind {α β : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {left right : Sql α} {next following : α → Sql β} {first second : ExecutionContext}
    (prefixes : BranchesCovered related left right first second)
    (tails : ∀ value (one other : ExecutionContext), related one other →
      BranchesCovered related (next value) (following value) one other) :
    BranchesCovered related (left.bind next) (right.bind following) first second := by
  intro result branch
  obtain ⟨prefixRun, prefixBranch, split⟩ := (Sql.branch_bind_iff left next _ _ _ result).mp branch
  obtain ⟨other, otherBranch, sameValue, sameOutputs, reached⟩ := prefixes prefixRun prefixBranch
  cases returned : prefixRun.value with
  | none =>
    simp only [returned] at split
    subst split
    have stopped : other.value = none := sameValue.symm.trans returned
    refine ⟨{ other with value := none }, ?_, rfl, sameOutputs, reached⟩
    refine (Sql.branch_bind_iff right following _ _ _ _).mpr ⟨other, otherBranch, ?_⟩
    simp [stopped]
  | some value =>
    simp only [returned] at split
    obtain ⟨last, lastBranch, rfl⟩ := split
    have sameReturned : other.value = some value := sameValue.symm.trans returned
    obtain ⟨lastOther, lastOtherBranch, lastValue, lastOutputs, lastReached⟩ :=
      tails value _ _ reached last lastBranch
    refine ⟨{ lastOther with outputs := other.outputs ++ lastOther.outputs }, ?_,
      lastValue, by simp [sameOutputs, lastOutputs], ?_⟩
    · refine (Sql.branch_bind_iff right following _ _ _ _).mpr ⟨other, otherBranch, ?_⟩
      simp only [sameReturned]
      exact ⟨lastOther, lastOtherBranch, rfl⟩
    · rw [← ExecutionContext.finish_append, ← ExecutionContext.finish_append] at lastReached
      simpa [sameOutputs] using lastReached

/-- Scoped agreement composes over a bind. If the prefixes agree under the relation at every pair
of related contexts, and each pair of continuations for the same returned value agrees under the
relation at every pair of related contexts, then the composed programs agree under the relation. The
reached contexts of the prefixes are related by the agreement of the prefixes, so no property of the
reached contexts is assumed. Proof sketch: {name}`RunsAgree.andThen` for the actual runs,
{name}`BranchesCovered.bind` for the branches of each direction, and the flipped relation for the
backward direction. -/
theorem Sql.ScopedOn.bind {α β : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {left right : Sql α} {next following : α → Sql β}
    (prefixes : Sql.ScopedOn related left right)
    (tails : ∀ value, Sql.ScopedOn related (next value) (following value)) :
    Sql.ScopedOn related (left.bind next) (right.bind following) := by
  intro first second entry
  have head := prefixes first second entry
  refine ⟨?_, BranchesCovered.bind head.forward fun value one other r =>
      (tails value one other r).forward, ?_⟩
  · rw [Sql.runFrom_bind, Sql.runFrom_bind]
    refine RunsAgree.andThen head.actual fun value returned => ?_
    exact (tails value _ _ head.actual.2.2).actual
  · exact BranchesCovered.bind head.backward fun value one other r =>
      (tails value other one r).backward

end Belay.Sqlite

/-! Scoped simulation (ADR 0017, S8). Full-state simulation compares complete final contexts. That
fails when a migration changes a part of the context that the interface never reads, for example the
counter of changes that an extra trigger update raises. A scoped simulation names a relation between
an old-interface context and a new-interface context. It then asks that each paired call agree under
that relation: equal results and outputs, and related final contexts. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls

/-- A scoped simulation of a pairing under a relation between contexts. For every call name and
argument, the old call and its partner agree under the relation ({name}`Sql.ScopedOn`) at every pair of
related contexts. This gives the call conditions of the scoped claim:

* equal results and outputs, for the actual run and for every raw, concrete, errored or stopped branch,
  in both directions;
* related contexts after the call, so the relation is closed under every call;
* normal execution from each context's own clock, index and connection.

The relation is the invariant. It says which parts of the two contexts may differ. The claim does not
say that the final contexts are equal. -/
def ScopedSimulation {Name : Type} {signature : Signature Name}
    (related : ExecutionContext → ExecutionContext → Prop) (pairing : Pairing signature) : Prop :=
  ∀ name argument, Sql.ScopedOn related (pairing.old.run name argument) (pairing.new.run name argument)

/-- The entry contract of a migration for a relation. For every context where the migration
succeeds at the original context and the predicate holds ({name}`Migration.Domain`), and for every
branch of the migration that returns, the original context is related to the context that the
migration reaches. The migrated context is the one that the quiet view gives
({name}`Sql.View.finish`): the migration's successful outputs are hidden, and the raw statement
index counts every step of the migration. A migration that fails or stops is outside the domain and
requires nothing. -/
def MigrationEntry {μ : Type} (migration : Sql μ) (admitted : ExecutionContext → Prop)
    (related : ExecutionContext → ExecutionContext → Prop) : Prop :=
  ∀ state, Migration.Domain migration admitted state →
    ∀ run, migration.Branch state.clock state.index state.connection run →
      ∀ value, run.value = some value → related state ((Sql.View.quiet migration).finish state run)

namespace ScopedSimulation

variable {Name : Type} {signature : Signature Name}
  {related : ExecutionContext → ExecutionContext → Prop} {pairing : Pairing signature}

/-- For every scoped simulation and every application, the application in the old interface agrees
with the same application in the new interface under the relation, at every pair of related contexts.
Equal values and outputs and related final contexts hold for the actual run and every branch, in both
directions. Later calls and their arguments can depend on earlier results. The final contexts are
related, not equal. Proof sketch: induction on the application. A pure application uses
{name}`Sql.ScopedOn.pure`. A call uses {name}`Sql.ScopedOn.bind` with the call's own agreement and the
induction hypothesis for the continuation of each result. -/
theorem application (simulation : ScopedSimulation related pairing) {α : Type}
    (application : Application signature α) :
    Sql.ScopedOn related (application.interp pairing.old) (application.interp pairing.new) := by
  induction application with
  | pure value => exact Sql.ScopedOn.pure related value
  | call name argument rest hypothesis =>
    exact Sql.ScopedOn.bind (simulation name argument) hypothesis

/-- For every scoped simulation, every application and every migration with an entry contract for
the relation: at every context in the migration domain and at every returning migration branch, the
old application from the original context agrees with the new application from the migrated context,
under the relation. The migrated context is the one that the quiet view gives. The comparison is
about the new application after the migration, not about the migration after the old application. A
claim about the old application and then the migration needs a proved relation between the migrated
result of the old application and the final context of the new application. Proof sketch: the entry
contract relates the two start contexts, and {name}`ScopedSimulation.application` applies. -/
theorem migrated {μ α : Type} {migration : Sql μ} {admitted : ExecutionContext → Prop}
    (simulation : ScopedSimulation related pairing) (entry : MigrationEntry migration admitted related)
    (application : Application signature α) (state : ExecutionContext)
    (domain : Migration.Domain migration admitted state) (run : SqlRun μ)
    (branch : migration.Branch state.clock state.index state.connection run)
    (value : μ) (returned : run.value = some value) :
    Sql.ScopedAt related (application.interp pairing.old) (application.interp pairing.new) state
      ((Sql.View.quiet migration).finish state run) :=
  simulation.application application _ _ (entry state domain run branch value returned)

end ScopedSimulation
end Belay.Sqlite

/-! The reverse direction of a scoped simulation (ADR 0017, S8). A pairing has an old and a new
interface. Its reverse pairing swaps the two. A scoped simulation of the pairing gives a scoped
simulation of the reverse pairing under the turned relation. That is a statement about the calls
only. A rollback also needs its own entry contract: a rollback migration must relate the reached
context to the context that it produces. The forward entry contract does not give it. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls

/-- The reverse of a pairing: the new interface becomes the old one, and the other way round. -/
def Calls.Pairing.swap {Name : Type} {signature : Signature Name} (pairing : Pairing signature) :
    Pairing signature :=
  ⟨pairing.new, pairing.old⟩

/-- The relation with its two arguments exchanged. -/
def ExecutionContext.turned (related : ExecutionContext → ExecutionContext → Prop) :
    ExecutionContext → ExecutionContext → Prop :=
  fun later earlier => related earlier later

namespace ScopedSimulation

variable {Name : Type} {signature : Signature Name}
  {related : ExecutionContext → ExecutionContext → Prop} {pairing : Pairing signature}

/-- A scoped simulation of a pairing under a relation is a scoped simulation of the reverse pairing
under the turned relation. Plain words: if each paired call agrees at every pair of related contexts,
then each reversed call agrees at every pair of contexts that are related the other way round. The
statement is about calls. It does not say that a rollback migration enters the turned relation.
Proof sketch: for a pair of turned-related contexts, the forward agreement at the swapped pair holds,
and {name}`Sql.ScopedAt.flip` turns it around. -/
theorem reverse (simulation : ScopedSimulation related pairing) :
    ScopedSimulation (ExecutionContext.turned related) pairing.swap :=
  fun name argument first second turned => (simulation name argument second first turned).flip

/-- Rollback safety, when its hypotheses hold. Take a scoped simulation of a pairing and a rollback
migration whose entry contract holds for the turned relation. Then for every application, every
context of the rollback domain and every returning rollback branch, the application in the new
interface, started at the original context, agrees with the application in the old interface, started
at the rolled-back context, under the turned relation. Proof sketch: {name}`ScopedSimulation.migrated`
for the reverse simulation. -/
theorem rolled_back {μ α : Type} {rollback : Sql μ} {admitted : ExecutionContext → Prop}
    (simulation : ScopedSimulation related pairing)
    (entry : MigrationEntry rollback admitted (ExecutionContext.turned related))
    (application : Application signature α) (state : ExecutionContext)
    (domain : Migration.Domain rollback admitted state) (run : SqlRun μ)
    (branch : rollback.Branch state.clock state.index state.connection run)
    (value : μ) (returned : run.value = some value) :
    Sql.ScopedAt (ExecutionContext.turned related) (application.interp pairing.new)
      (application.interp pairing.old) state ((Sql.View.quiet rollback).finish state run) :=
  simulation.reverse.migrated entry application state domain run branch value returned

end ScopedSimulation
end Belay.Sqlite
