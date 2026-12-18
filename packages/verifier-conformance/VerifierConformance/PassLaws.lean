module

public import Belay.Sqlite.Model.Exec -- shake: keep (ADR 0036 D4)
public import VerifierConformance.Pass
import Belay.Sqlite.Model -- shake: keep (ADR 0036 D4)
import all VerifierConformance.Pass
import all VerifierConformance.Trace

public section

set_option doc.verso true

/-! A halting pass records the final outcome and support check of the resolved script. -/

namespace Belay.Sqlite.Model.Conformance

/-- For every position, script of statements with values and state, the last observation of the
pass is the
observation of {lit}`runSqlFrom`'s outcome. Proof sketch: induction on the script; a halt
ends both with the same outcome, and a continuing step moves both to the next state. -/
theorem passFrom_final (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState) :
    (passFrom position script state).observations.getLast? =
      some (observeOutcome (runSqlFrom position script state)) := by
  induction script generalizing position state with
  | nil => simp [passFrom, runSqlFrom_nil, observeState]
  | cons entry rest ih =>
    obtain ⟨statement, parameters⟩ := entry
    cases h : advanceRun position statement state
        (SqlState.statementRun state (state.clock position) parameters statement) with
    | next next =>
      have later := ih (position + 1) next
      simp only [passFrom, runSqlFrom_cons, advance_eq, h] at later ⊢
      rw [List.getLast?_cons, later]
      rfl
    | halt outcome => simp [passFrom, runSqlFrom_cons, advance_eq, h]

/-- For every script of statements with values and starting database, the last observation of
{name}`trace` is the
observation of {lit}`runSql`'s outcome: conformance traces and verifier proofs refer to
the same execution. -/
theorem trace_final (script : List (Resolved.Statement × List Value)) (initial : Database) :
    (trace script initial).getLast? = some (observeOutcome (runSql script initial)) := by
  rw [runSql_eq]
  exact passFrom_final 0 script { database := initial }

/-- For every position, script of statements with values and state, the support verdict of the
pass is
{lit}`supportedSqlFrom`. Proof sketch: induction on the script; both check the statement,
then stop at a halt or continue with the same next state. -/
theorem passFrom_supported (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState) :
    (passFrom position script state).supported = supportedSqlFrom position script state := by
  induction script generalizing position state with
  | nil => simp only [passFrom, supportedSqlFrom_nil]
  | cons entry rest ih =>
    obtain ⟨statement, parameters⟩ := entry
    cases h : advanceRun position statement state
        (SqlState.statementRun state (state.clock position) parameters statement) with
    | next next => simp [passFrom, supportedSqlFrom_cons, h, ih]
    | halt outcome => simp [passFrom, supportedSqlFrom_cons, h]

end Belay.Sqlite.Model.Conformance
