import Belay.Sqlite.Program.RunLaws
import Std

set_option doc.verso true

/-! The laws of the environment of a run (ADR 0017, D3; ADR 0024, D1): a run does not depend on
the clock of its environment while no statement reads the clock, and it does not depend on the
counters of its environment while no statement calls a counter function that the run does not
know. {lit}`Script.run_env` states both for the run of a script, {lit}`Sql.run_env` for the run of
a program. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every start database and two model results with valid final databases, equal
predicates, outputs, value, database, snapshot and settings
give equal runs. Connection counters and clock functions do not occur in the bundle.
Proof sketch: replace equal fields. Proof irrelevance identifies the validity proofs. -/
theorem Run.ofValid_congr {α : Type} (start : Database) {first second : SqlRun α}
    {left right : Bags.Ranked (List Value) → Prop} (meanings : left = right)
    (firstValid : first.connection.state.database.Valid Profile.pinned)
    (secondValid : second.connection.state.database.Valid Profile.pinned)
    (outputs : first.outputs = second.outputs) (value : first.value = second.value)
    (database : first.connection.state.database = second.connection.state.database)
    (snapshot : first.connection.state.snapshot = second.connection.state.snapshot)
    (foreignKeys : first.connection.foreignKeys = second.connection.foreignKeys)
    (recursiveTriggers : first.connection.recursiveTriggers = second.connection.recursiveTriggers) :
    Run.ofValid start first firstValid left =
      Run.ofValid start second secondValid right := by
  rcases first with ⟨⟨firstOutputs, ⟨⟨firstDatabase, firstSnapshot, firstClock, firstCounters⟩, firstForeign, firstRecursive⟩⟩, firstValue⟩
  rcases second with ⟨⟨secondOutputs, ⟨⟨secondDatabase, secondSnapshot, secondClock, secondCounters⟩, secondForeign, secondRecursive⟩⟩, secondValue⟩
  simp only at outputs value database snapshot foreignKeys recursiveTriggers
  subst outputs value database snapshot foreignKeys recursiveTriggers right
  rfl

/-- For every program, optional clock, index and two connections where the first knows fewer
counters ({name}`Belay.Sqlite.Model.Connection.LessKnown`): if no output of the run on the first
connection ends at an unknown counter ({name}`Output.endsAtUnknownCounter`), the runs of the program
({name}`Sql.runFrom`) have the same outputs and the same value, and end on connections where the
first knows fewer counters. Proof sketch: induction on the program; each statement takes
related steps ({name}`Belay.Sqlite.Model.runScriptStep_counters`), and a step that ends the run
ends both runs with the same reason. -/
theorem Sql.runFrom_counters {α : Type} (program : Sql α) (clock : Option Clock) :
    ∀ (index : Nat) {first second : Connection}, first.LessKnown second →
      (∀ output ∈ (program.runFrom clock index first).outputs, output.endsAtUnknownCounter = false) →
        (program.runFrom clock index first).outputs = (program.runFrom clock index second).outputs ∧
          (program.runFrom clock index first).value = (program.runFrom clock index second).value ∧
          (program.runFrom clock index first).connection.LessKnown (program.runFrom clock index second).connection := by
  induction program with
  | pure value => intro index first second same _; exact ⟨rfl, rfl, same⟩
  | exec statement values rest later =>
    intro index first second same modeled
    have step := runScriptStep_counters runContext clock index same statement values
    simp only [Sql.runFrom] at modeled ⊢
    cases firstStep : runScriptStep runContext clock index first statement values with
    | ended reason =>
      rw [firstStep] at step
      simp only [firstStep] at modeled
      rcases step with ⟨kind, known⟩ | sameStep
      · injection known with reasonOf
        have ends := modeled (.unmodeled reason) (by simp)
        rw [reasonOf, Output.endsAtUnknownCounter_of_reason] at ends
        exact absurd ends (by decide)
      · cases secondStep : runScriptStep runContext clock index second statement values with
        | ended other =>
          rw [secondStep] at sameStep
          change reason = other at sameStep
          subst sameStep
          exact ⟨rfl, rfl, same⟩
        | continued otherOutput otherNext otherOthers => rw [secondStep] at sameStep; exact absurd sameStep id
    | continued output next others =>
      rw [firstStep] at step
      rcases step with ⟨kind, known⟩ | sameStep
      · exact absurd known (by simp)
      · cases secondStep : runScriptStep runContext clock index second statement values with
        | ended other => rw [secondStep] at sameStep; exact absurd sameStep id
        | continued otherOutput otherNext otherOthers =>
          rw [secondStep] at sameStep
          obtain ⟨⟨sameOutput, sameNext⟩, _⟩ := sameStep
          subst sameOutput
          simp only [firstStep] at modeled ⊢
          have inner := later output (index + 1) sameNext
            (fun found member => modeled found (List.mem_cons_of_mem _ member))
          exact ⟨by simp only [inner.1], inner.2.1, inner.2.2⟩

/-- Equal first outputs from a clockless connection and one with more known counters give the
same permitted predicate for the same statement, database and settings. Proof sketch: a
permitted output on the first connection implies that the resolved statement reads no clock
and all counters that it reads are known. Its meaning then sees identical inputs. -/
private theorem firstPermits_env (context : ResolveContext) (clock : Option Clock) (index : Nat)
    {first second : Connection} (same : first.LessKnown second)
    (statement : Syntax.Statement) (values : List Value)
    (outputs : (runScriptStep context none index first statement values).output =
      (runScriptStep context clock index second statement values).output) :
    runScriptPermits context none index first statement values =
      runScriptPermits context clock index second statement values := by
  funext result
  apply propext
  by_cases permitted : (runScriptStep context none index first statement values).output.isPermitted
  · have step := runScriptStep_output context none index first statement values
    have observed := permitted
    rw [step] at observed
    have state : first.resolveState = second.resolveState := by
      simp only [Connection.resolveState, same.1.1, same.1.2.1, same.2.1, same.2.2]
    cases resolved : resolveStatement context first.resolveState statement with
    | error _ => simp [resolved, Output.isPermitted] at observed
    | ok pair =>
      obtain ⟨resolvedStatement, after⟩ := pair
      simp only [resolved, resolvedStepOutput] at observed
      cases reads : resolvedStatement.readsClock with
      | true => simp [statementClock, reads, Output.isPermitted] at observed
      | false =>
        have firstClock : statementClock none index resolvedStatement = some 0 := by
          simp [statementClock, reads]
        have secondClock : statementClock clock index resolvedStatement = some 0 := by
          simp [statementClock, reads]
        rw [firstClock] at observed
        cases known : first.state.counters.firstUnknown resolvedStatement.counterReads with
        | some kind => simp [known, Output.isPermitted] at observed
        | none =>
          rw [runScriptPermits_iff_meaningPermits permitted resolved firstClock,
            runScriptPermits_iff_meaningPermits (outputs ▸ permitted)
                (state ▸ resolved) secondClock]
          have view := (same.1.2.2.2.view_eq known).1
          cases resolvedStatement <;> simp only [Resolved.Statement.MeaningPermits, view, same.1.1]
  · exact runScriptPermits_iff_of_output_eq outputs (Bool.eq_false_iff.mpr permitted) result

/-- For every program, database and environment: if no output of the run under
{name}`Env.default` is {name}`Output.unmodeled` with the reason {name}`clockUnmodeled`, which a
statement that reads the clock gives in a run without a clock, and none ends at an unknown counter
({name}`Output.endsAtUnknownCounter`), which a statement that calls a counter function gives when the
run does not know the counter, the run in the environment is the run under {name}`Env.default`: the
same value, outputs, databases, transaction and settings. Proof sketch: the runs from the counters
of the environment and from unknown counters have the same outputs ({name}`Sql.runFrom_counters`), so
the clock does not change the run from the counters of the environment ({name}`Sql.runFrom_env`);
the bundled runs follow ({name}`Run.ofValid_congr`). -/
theorem Sql.run_env {α : Type} (program : Sql α) (db : Database) (env : Env)
    (clockFree : Output.unmodeled clockUnmodeled ∉ (program.run db).outputs)
    (countersKnown : ∀ output ∈ (program.run db).outputs, output.endsAtUnknownCounter = false) :
    program.run db env = program.run db := by
  have lessKnown : (db.raw.connection {}).LessKnown (db.raw.connection env.counters) :=
    ⟨⟨rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩, rfl, rfl⟩
  have counters := Sql.runFrom_counters program none 0 lessKnown
    (fun output member => countersKnown output member)
  have clock := Sql.runFrom_env program env.clock 0 (db.raw.connection env.counters) (by
    rw [← counters.1]
    exact clockFree)
  obtain ⟨sameOutputs, sameValue, ⟨sameDatabase, sameSnapshot, _, _⟩, sameForeign, sameRecursive⟩ := counters
  unfold Sql.run
  refine Run.ofValid_congr db ?_ _ _
    (by simpa only [clock, Env.default] using sameOutputs.symm)
    (by simpa only [clock, Env.default] using sameValue.symm)
    (by simpa only [clock, Env.default] using sameDatabase.symm)
    (by simpa only [clock, Env.default] using sameSnapshot.symm)
    (by simpa only [clock, Env.default] using sameForeign.symm)
    (by simpa only [clock, Env.default] using sameRecursive.symm)
  cases program with
  | pure _ => rfl
  | exec st values rest =>
    apply Eq.symm
    apply firstPermits_env runContext env.clock 0 lessKnown
    have eq := congrArg List.head? (sameOutputs.trans
      (congrArg (fun run : SqlRun α => run.outputs) clock.symm))
    simp only [Sql.runFrom] at eq
    revert eq
    cases runScriptStep runContext none 0 db.raw.connection st values <;>
      cases runScriptStep runContext env.clock 0 (db.raw.connection env.counters) st values <;>
      simp [RunStep.output]

/-- {lit}`Script.run_env`: for every script, database and environment, if no output of the run of
the script under {name}`Env.default` is {name}`Output.unmodeled` with the reason
{name}`clockUnmodeled`, which a statement that reads the clock gives in a run without a clock,
and none ends at an unknown counter ({name}`Output.endsAtUnknownCounter`), the run in the
environment is the run under {name}`Env.default`. The hypotheses are about the run, because
whether a statement reads the clock depends on its resolution: a date function of a column or of a
parameter reads it. Proof sketch: {name}`Sql.run_env` of the program {name}`send`. -/
theorem Script.run_env (script : Script) (db : Database) (env : Env)
    (clockFree : Output.unmodeled clockUnmodeled ∉ (db.run script).outputs)
    (countersKnown : ∀ output ∈ (db.run script).outputs, output.endsAtUnknownCounter = false) :
    db.run script env = db.run script :=
  Sql.run_env (send script) db env clockFree countersKnown

/-! Actual and permitted observations share one representation for execution comparisons. -/

/-- An actual observation and the predicate of permitted observations. For example,
use the identity observer to retain complete results, or a projection to compare
only visible fields. The actual observation remains separate from the predicate. -/
def observationProfile {Result Observation : Type} (actual : Result)
    (branches : Result → Prop) (observe : Result → Observation) :
    Observation × (Observation → Prop) :=
  (observe actual, fun observed => ∃ result, branches result ∧ observe result = observed)

/-- Equal profiles have equal actual observations. Proof sketch: project the first
component of the pair; equality of the permitted observations alone is insufficient. -/
theorem observationProfile_actual {Left Right Observation : Type}
    {actualLeft : Left} {actualRight : Right} {left : Left → Prop} {right : Right → Prop}
    {observeLeft : Left → Observation} {observeRight : Right → Observation}
    (same : observationProfile actualLeft left observeLeft = observationProfile actualRight right observeRight) :
    observeLeft actualLeft = observeRight actualRight := congrArg Prod.fst same

/-- Two profiles are equal exactly when their actual observations agree and each
observation is permitted on one side exactly when it is permitted on the other.
Proof sketch: pair equality and function extensionality separate the two components. -/
theorem observationProfile_eq_iff {Left Right Observation : Type}
    {actualLeft : Left} {actualRight : Right} {left : Left → Prop} {right : Right → Prop}
    {observeLeft : Left → Observation} {observeRight : Right → Observation} :
    observationProfile actualLeft left observeLeft = observationProfile actualRight right observeRight ↔
      observeLeft actualLeft = observeRight actualRight ∧ ∀ observed,
        (∃ result, left result ∧ observeLeft result = observed) ↔
        (∃ result, right result ∧ observeRight result = observed) := by
  constructor
  · intro same
    exact ⟨observationProfile_actual same, fun observed =>
      Iff.of_eq (congrArg (fun profile => profile.2 observed) same)⟩
  · rintro ⟨actual, possible⟩
    exact Prod.ext actual (funext fun observed => propext (possible observed))

/-- Identity profiles agree exactly when the actual results agree and both sides
permit the same results. Proof sketch: each identity observation identifies its result. -/
theorem observationProfile_id_eq_iff {Result : Type}
    {actualLeft actualRight : Result} {left right : Result → Prop} :
    observationProfile actualLeft left id = observationProfile actualRight right id ↔
      actualLeft = actualRight ∧ ∀ result, left result ↔ right result := by
  simp only [observationProfile_eq_iff, id_eq, exists_eq_right]

/-- Equal profiles remain equal under new observers if matching permitted results
have equal new observations. Both actual results must be permitted. No claim is
required for pairs whose old observations differ. Proof sketch: reuse each old
branch match and apply the observer implication, including to the actual results. -/
theorem observationProfile_transport {Left Right Old New : Type}
    {actualLeft : Left} {actualRight : Right} {left : Left → Prop} {right : Right → Prop}
    {oldLeft : Left → Old} {oldRight : Right → Old} {newLeft : Left → New} {newRight : Right → New}
    (same : observationProfile actualLeft left oldLeft = observationProfile actualRight right oldRight)
    (actualL : left actualLeft) (actualR : right actualRight)
    (transport : ∀ one two, left one → right two → oldLeft one = oldRight two → newLeft one = newRight two) :
    observationProfile actualLeft left newLeft = observationProfile actualRight right newRight := by
  obtain ⟨actual, possible⟩ := observationProfile_eq_iff.mp same
  apply observationProfile_eq_iff.mpr
  refine ⟨transport _ _ actualL actualR actual, fun observed => ?_⟩
  constructor
  · rintro ⟨one, branch, seen⟩
    obtain ⟨two, matched, equal⟩ := (possible (oldLeft one)).mp ⟨one, branch, rfl⟩
    exact ⟨two, matched, (transport one two branch matched equal.symm).symm.trans seen⟩
  · rintro ⟨two, branch, seen⟩
    obtain ⟨one, matched, equal⟩ := (possible (oldRight two)).mpr ⟨two, branch, rfl⟩
    exact ⟨one, matched, (transport one two matched branch equal).trans seen⟩

/-- If each side permits exactly its actual result, equal actual observations give
equal profiles. Proof sketch: substitute each permitted result with its actual
result, so both predicates describe the same single observation. -/
theorem observationProfile_of_singletons {Left Right Observation : Type}
    {actualLeft : Left} {actualRight : Right} {left : Left → Prop} {right : Right → Prop}
    {observeLeft : Left → Observation} {observeRight : Right → Observation}
    (onlyLeft : ∀ result, left result ↔ result = actualLeft)
    (onlyRight : ∀ result, right result ↔ result = actualRight)
    (same : observeLeft actualLeft = observeRight actualRight) :
    observationProfile actualLeft left observeLeft = observationProfile actualRight right observeRight := by
  apply observationProfile_eq_iff.mpr
  simp only [onlyLeft, onlyRight, exists_eq_left, same, iff_self, implies_true, and_self]

end Belay.Sqlite
