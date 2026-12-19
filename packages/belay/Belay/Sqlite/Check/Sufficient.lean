import Belay.Sqlite.Claims.Reads

set_option doc.verso true

/-! Compute the schema, table and read certificates needed for read preservation. -/

namespace Belay.Sqlite.KeptRead
open Model

/-- Check a single read of the named table against the schema before and after the migration.
The analysis uses the table's original width. A successful check matches both resolved
reads to one certificate and follows the table to its final position. A false result
gives no conclusion. Use the SQL table name, for example {lean}`name! "sessions"`. -/
def preservesCheck (name : Identifier) (schema : Database) (migration query : Script) : Bool :=
  let initial := schema.raw.connection.resolveState
  match query.statements, resolveFrom runContext 0 initial (migration.statements.map Prod.fst) with
  | [(statement, _)], .ok (path, final) =>
    match schema.raw.catalog.findTable name, final.catalog.findTable name,
        resolveStatement runContext initial statement, resolveStatement runContext final statement with
    | some (p, shape), some (q, _), .ok (before, _), .ok (afterRead, _) =>
      match ReadAnalysis.analyze shape.columns.length before with
      | .certified certificate =>
        certificate.position == p && initial.tablePosition path migration.statements.length p == some q &&
          afterRead == (certificate.moved q).statement afterRead.resultNames
      | .unknown _ => false
    | _, _, _, _ => false
  | _, _ => false

/-- For every schema, migration and single read, a positive check on a reference
script proves preservation of the read when its step agrees with the reference step
on every connection, clock, index and parameter list. The reference can be the read
itself. On every database with the schema's catalog and every complete environment,
a successful migration preserves both the actual and branch observations of the read.
The claim imposes no obligation on a failed migration. The comparison uses the actual
read's parameter values and ignores the reference script's bindings. For example,
{lit}`preserves_of_check (name! "sessions") allSessions (by decide +kernel)` uses the
sessions read as its own reference. Proof sketch: the checker supplies the table frame and resolutions of the
reference. Use step agreement to transport its scans to the actual read and apply
{name}`preserves`. -/
theorem preserves_of_check (name : Identifier) {schema : Database} {migration query : Script}
    (reference : Script) (checked : preservesCheck name schema migration reference = true)
    (readOnly : query.isQuery = true := by check_query)
    (same : ∀ statement values, query.statements = [(statement, values)] →
      ∃ compared bindings, reference.statements = [(compared, bindings)] ∧
        ∀ clock index connection parameters,
          runScriptStep runContext clock index connection statement parameters =
            runScriptStep runContext clock index connection compared parameters := by
      intro statement values head
      exact ⟨statement, values, head, fun _ _ _ _ => rfl⟩) :
    Migration.QueryPreserves (send migration) query (·.HasCatalog schema) readOnly := by
  obtain ⟨statements⟩ := query
  rcases statements with _ | ⟨⟨statement, values⟩, _ | ⟨_, _⟩⟩ <;>
    simp only [Script.isQuery] at readOnly <;> try contradiction
  obtain ⟨compared, bindings, head, agrees⟩ := same statement values rfl
  simp only [preservesCheck, head] at checked
  split at checked <;> try contradiction
  rename_i _ _ _ _ _ _ listed _
  cases listed
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨place, frame⟩, moved⟩ := checked
  rename_i certified
  have analyzed := ReadAnalysis.analyze_sound certified
  have scans {witness : ReadCertificate} (valid : witness.Valid) (connection : Connection)
      {names state} (resolved : resolveStatement runContext connection.resolveState compared =
        .ok (witness.statement names, state)) : witness.Scans runContext statement connection := by
    refine ⟨names, ?_⟩
    intro clock index parameters table present
    have calm := valid.statement_calm names
    change (Resolved.Statement.query (Resolved.Query.simple [Resolved.QuerySource.first witness.position]
      witness.filter witness.columns names) []).Calm at calm
    change resolveStatement _ _ _ = .ok (.query (witness.query names) [], _) at resolved
    rw [agrees clock index connection parameters, runScriptStep_query_eq resolved]
    simp [statementClock, calm.readsClock, calm.counterReads, ReadCertificate.query,
      Resolved.Query.simpleTable_checks parameters present calm, Resolved.Query.outputOn,
        dispatchedEffect, queryEffect, Output.ofResults_singleton,
      Bags.Ranked.canon_canon, Output.bag]
    rw [Resolved.Query.nestedAnswer_nil _ _ _ _ _ rfl]
  apply KeptRead.preserves values readOnly (name := name) (by assumption) (by assumption) analyzed.1 analyzed.2.1
    ?_ place frame (by assumption) ?_
  · intro connection same
    obtain ⟨names, equal⟩ := analyzed.2.2
    apply scans analyzed.1 connection (names := names)
    rw [same, ← equal]
    assumption
  · intro connection same
    apply scans (analyzed.1.moved _) connection
    rw [same, ← moved]
    assumption

end Belay.Sqlite.KeptRead

/-! Sound three-valued tests for propositions about SQLite. The caller can use the proof
attached to either definite outcome. -/

namespace Belay.Sqlite.Check

open Model

/-- The result of a compiled test of a proposition ({lit}`SufficientTest`). -/
inductive TestOutcome where
  /-- The proposition holds. -/
  | holds
  /-- The proposition is false. -/
  | fails
  /-- The test cannot decide the proposition, for example because a run of a program in it
  reaches an output {name}`Model.Output.permitted`. -/
  | undecided
  deriving DecidableEq, Repr, Inhabited

namespace TestOutcome

/-- The outcome of a negation: holds and fails change places, undecided stays. -/
def not : TestOutcome → TestOutcome
  | .holds => .fails
  | .fails => .holds
  | .undecided => .undecided

/-- The outcome of a conjunction: fails when one part fails, holds when both parts hold, else
undecided. The second part is computed only when the first part does not fail. For example,
{assert}`TestOutcome.fails.and .undecided = .fails`. -/
@[macro_inline] def and (first second : TestOutcome) : TestOutcome :=
  match first with
  | .fails => .fails
  | .holds => second
  | .undecided => match second with
    | .fails => .fails
    | .holds | .undecided => .undecided

/-- The outcome of a disjunction: holds when one part holds, fails when both parts fail, else
undecided. The second part is computed only when the first part does not hold. For example,
{assert}`TestOutcome.holds.or .undecided = .holds`. -/
@[macro_inline] def or (first second : TestOutcome) : TestOutcome :=
  match first with
  | .holds => .holds
  | .fails => second
  | .undecided => match second with
    | .holds => .holds
    | .fails | .undecided => .undecided

/-- The outcome of an implication: holds when the premise fails or the conclusion holds, fails
when the premise holds and the conclusion fails, else undecided. The conclusion is computed only
when the premise does not fail. For example,
{assert}`TestOutcome.fails.implies .undecided = .holds`. -/
@[macro_inline] def implies (premise conclusion : TestOutcome) : TestOutcome :=
  premise.not.or conclusion

end TestOutcome

/-- A compiled test of a proposition. Its outcome {name}`TestOutcome.holds` proves the proposition,
and its outcome {name}`TestOutcome.fails` proves the negation. The outcome
{name}`TestOutcome.undecided` proves nothing. Give the outcome undecided when a run of a program
in the proposition reaches an output {name}`Model.Output.permitted` and the test cannot decide the
proposition there. -/
class SufficientTest (proposition : Prop) where
  /-- The compiled outcome. -/
  outcome : TestOutcome
  /-- For this proposition: if the outcome is {name}`TestOutcome.holds`, the proposition holds. -/
  holds_of_outcome : outcome = .holds → proposition
  /-- For this proposition: if the outcome is {name}`TestOutcome.fails`, the proposition is false.
  The screen relies on this law: it proposes a database as a counterexample only when the
  outcome of the conclusion fails there. -/
  false_of_outcome : outcome = .fails → ¬ proposition

/-- The test of a decidable proposition is its decision. It is exact. The instance has a low
priority, so that the tests below replace the decisions that are not compiled. -/
instance (priority := low) SufficientTest.ofDecidable (proposition : Prop) [Decidable proposition] :
    SufficientTest proposition :=
  ⟨if proposition then .holds else .fails, by split <;> simp_all, by split <;> simp_all⟩

/-- Apply a test to an equivalent claim. Both claims have the same outcome. -/
@[instance_reducible] def SufficientTest.transfer {p q : Prop} (test : SufficientTest p)
    (law : p ↔ q) : SufficientTest q :=
  ⟨test.outcome, fun h => law.mp (test.holds_of_outcome h),
    fun h proof => test.false_of_outcome h (law.mpr proof)⟩

/-- The test of a negation swaps the outcomes holds and fails of the test of its part
({name}`TestOutcome.not`). -/
instance SufficientTest.not (proposition : Prop) [test : SufficientTest proposition] :
    SufficientTest (¬ proposition) :=
  ⟨test.outcome.not,
    fun outcome => test.false_of_outcome (by revert outcome; cases test.outcome <;> decide),
    fun outcome negation => negation
      (test.holds_of_outcome (by revert outcome; cases test.outcome <;> decide))⟩

/-- The test of a conjunction combines the tests of its parts by {name}`TestOutcome.and`: it fails
when one part fails, also when the other part is undecided. Compiled code computes the second
test only when the first test does not fail. -/
@[macro_inline] instance SufficientTest.and (first second : Prop) [firstTest : SufficientTest first]
    [secondTest : SufficientTest second] : SufficientTest (first ∧ second) :=
  ⟨firstTest.outcome.and secondTest.outcome, fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, holdsOne, _⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.and],
  fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, _, failsOne⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.and]⟩

/-- The test of a disjunction combines the tests of its parts by {name}`TestOutcome.or`: it holds
when one part holds, also when the other part is undecided. Without it, a disjunction with a
claim about a program falls back to its decision, which is not compiled. Compiled code
computes the second test only when the first test does not hold. -/
@[macro_inline] instance SufficientTest.or (first second : Prop) [firstTest : SufficientTest first]
    [secondTest : SufficientTest second] : SufficientTest (first ∨ second) :=
  ⟨firstTest.outcome.or secondTest.outcome, fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, holdsOne, _⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.or],
  fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, _, failsOne⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.or]⟩

/-- The test of an implication combines the tests of its parts by {name}`TestOutcome.implies`: it
holds when the premise fails or the conclusion holds, and fails when the premise holds and the
conclusion fails. Compiled code computes the test of the conclusion only when the test of the
premise does not fail. -/
@[macro_inline] instance SufficientTest.implies (premise conclusion : Prop)
    [premiseTest : SufficientTest premise] [conclusionTest : SufficientTest conclusion] :
    SufficientTest (premise → conclusion) :=
  ⟨premiseTest.outcome.implies conclusionTest.outcome, fun outcome => by
    revert outcome premiseTest conclusionTest
    intro ⟨one, _, failsOne⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.implies, TestOutcome.or, TestOutcome.not],
  fun outcome => by
    revert outcome premiseTest conclusionTest
    intro ⟨one, holdsOne, _⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.implies, TestOutcome.or, TestOutcome.not]⟩

end Belay.Sqlite.Check
