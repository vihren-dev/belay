import Belay.Sqlite.Programs.Reasoning.ExecutionSpecifications

set_option doc.verso true

/-!
What a program that selects one value and then uses it checks in a fresh run (ADR 0017, S6). A
universal claim about such a program needs three facts: the check of the single-value query is a
statement about its one step ({lit}`check_single_of_statement`), the value that the query returns
is one of the values that the output offers ({lit}`selectedValues`), and a SELECT leaves the
connection as it was ({name}`Belay.Sqlite.Model.runScriptStep_select_keeps`).
-/

namespace Belay.Sqlite
open Belay.Sqlite Model

/-- For every script of one statement and every post and context: a program that reads the single
value of the script checks the post exactly when the step of the statement continues, and the post
holds for every execution of the statement and every selected output of it, with the single value of
its rows, at the context after that execution.
Proof sketch: {name}`check_single` and {name}`check_query`; unpack the one statement of the script. -/
theorem check_single_of_statement {statement : Syntax.Statement} {values : List Value}
    (script : Script) (one : script.statements.length = 1) (isStatement : script.statements = [(statement, values)])
    (post : Option Value → ExecutionContext → Prop) (state : ExecutionContext) :
    (single script one).check post state ↔
      match runScriptStep runContext state.clock state.index state.connection statement values with
      | .ended _ => False
      | .continued actual connection others =>
        ∀ found ∈ (RunStep.continued actual connection others).executions, ∀ selected,
          OutputChoice
              (runScriptPermits runContext state.clock state.index state.connection statement
                  values) found.output selected →
            post (singleValue (queryResult selected)) (state.next selected found.next) := by
  rw [check_single, check_query]
  obtain ⟨statements⟩ := script
  simp only at isStatement
  subst isStatement
  rfl

/-- The single values that the rows of an output offer: the value of the output itself, and the
value of each alternative of a choice, each read from the rows of the alternative in the order of
its sample ({name}`sampleRows`). -/
def selectedValues (output : Output) : List Value :=
  (singleValue (queryResult output) :: match output with
    | .oneOf alternatives => alternatives.map fun result => singleValue (.ok (sampleRows result))
    | .done _ | .rows _ | .error _ | .unmodeled _ | .permitted _ => []).filterMap id

/-- For every predicate of permitted results, every output that is not {name}`Output.permitted`,
every selected output of it and every value: if the selected output has the value as its single
value, then {name}`selectedValues` of the output contains the value. An output
{name}`Output.permitted` does not list the results that it permits, so the premise is needed. Proof
sketch: a selected output is the output or one alternative of a choice. -/
theorem mem_selectedValues {permits : Bags.Ranked (List Value) → Prop} {output selected : Output}
    {next : Value} (listed : output.isPermitted = false)
        (choice : OutputChoice permits output selected)
    (single : singleValue (queryResult selected) = some next) : next ∈ selectedValues output := by
  unfold selectedValues
  rcases choice with rfl | choice
  · simp [single]
  · cases output <;> simp [Output.isPermitted] at choice listed
    rename_i alternatives
    obtain ⟨rows, mem, rfl⟩ := choice
    simp only [List.mem_filterMap, List.mem_cons, List.mem_map]
    exact ⟨some next, Or.inr ⟨rows, mem, by simpa [queryResult] using single⟩, rfl⟩

/-- For every output, every selected output of it and every value: if the selected output has a
single value, the output is not an error. Proof sketch: an error has no single value, and a choice
whose alternative has one is not an error. -/
theorem not_error_of_single {permits : Bags.Ranked (List Value) → Prop} {output selected : Output}
    {next : Value}
    (choice : OutputChoice permits output selected)
    (single : singleValue (queryResult selected) = some next) : output.isError = false := by
  rcases choice with rfl | choice
  · cases selected <;> simp_all [queryResult, singleValue, Output.isError]
  · cases output <;> simp at choice <;> simp [Output.isError]

/-- For every database and every two counters: the resolution state of the idle connection does not
depend on the counters. Proof sketch: the resolution state reads only the database of the connection
and the settings that the idle connection fixes, so both sides unfold to the same value. -/
theorem connection_resolveState (raw : Database.Raw) (first second : Counters) :
    (raw.connection first).resolveState = (raw.connection second).resolveState := rfl

end Belay.Sqlite
