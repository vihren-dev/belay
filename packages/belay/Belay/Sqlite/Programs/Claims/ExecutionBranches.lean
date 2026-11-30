import Belay.Sqlite.Programs.Reasoning.ExecutionContext

set_option doc.verso true

namespace Belay.Sqlite
open Model

/-- A permitted observation of one continued step is its actual raw output, a concrete ranked
result listed by an actual {name}`Output.oneOf`, or, for an actual {name}`Output.permitted`, the
output {name}`Output.rows` of each result that the predicate {lit}`permits` holds for (ADR 0035
D9, rule (p2)). Repetition does not add observations; an empty list still permits the raw
wrapper. Other outputs permit only themselves. The predicate is an argument, so this definition
reads no meaning of a query; {lit}`Sql.Branch` gives it {name}`runScriptPermits`. -/
def OutputChoice (permits : Bags.Ranked (List Value) → Prop) (actual selected : Output) : Prop :=
  selected = actual ∨ match actual with
    | .oneOf alternatives => ∃ result ∈ alternatives, selected = .rows result
    | .permitted _ => ∃ result, permits result ∧ selected = .rows result
    | .done _ | .rows _ | .error _ | .unmodeled _ => False

/-- A complete execution branch from the supplied clock, index and full connection.
Pure returns immediately. A stopping model step retains its reason and connection and
returns no value. A continued step chooses one of the executions of its statement
({name}`RunStep.executions`) and an allowed observation of that execution's output
({name}`OutputChoice` with {name}`runScriptPermits` of the step), passes the
observation to the continuation, which runs from the connection of that execution, and records the
observation in the trace. SQL errors continue in the same way as other modeled outputs. Every step
uses {name}`runScriptStep`; this relation adds no evaluator. -/
inductive Sql.Branch {α : Type} : Sql α → Option Clock → Nat → Connection → SqlRun α → Prop where
  /-- Pure returns its value without changing the connection or producing an output. -/
  | pure (value : α) (clock : Option Clock) (index : Nat) (connection : Connection) :
      Branch (.pure value) clock index connection { outputs := [], connection, value := some value }
  /-- A stopping step records its reason and does not execute the continuation. -/
  | stopped {statement values rest clock index connection reason}
      (step : runScriptStep runContext clock index connection statement values = .ended reason) :
      Branch (.exec statement values rest) clock index connection
        { outputs := [.unmodeled reason], connection, value := none }
  /-- A continued step passes the selected output of the chosen execution and the exact next
  connection of that execution to the next program, at the next index with the same clock, and
  prefixes that output to its trace. -/
  | continued {statement values rest clock index connection actual next others found selected result}
      (step : runScriptStep runContext clock index connection statement values = .continued actual next others)
      (member : found ∈ (RunStep.continued actual next others).executions)
      (choice : OutputChoice (runScriptPermits runContext clock index connection statement values)
        found.output selected)
      (later : Branch (rest selected) clock (index + 1) found.next result) :
      Branch (.exec statement values rest) clock index connection
        { result with outputs := selected :: result.outputs }

/-- A continued step with the model's own execution: the branch that passes the selected output
of the step's own output and its next connection. It is {name}`Sql.Branch.continued` with the first
execution of the step. Proof sketch: the own execution is the head of the executions. -/
theorem Sql.Branch.continued_own {α : Type} {statement values rest clock index connection actual next others selected}
    {result : SqlRun α}
    (step : runScriptStep runContext clock index connection statement values = .continued actual next others)
    (choice : OutputChoice (runScriptPermits runContext clock index connection statement values)
      actual selected)
    (later : Branch (rest selected) clock (index + 1) next result) :
    Branch (.exec statement values rest) clock index connection
      { result with outputs := selected :: result.outputs } :=
  .continued (found := { output := actual, next }) step (by simp [RunStep.executions]) choice later

/-- For any predicate and actual output, choosing that raw output is permitted, including an
empty alternative wrapper. Proof sketch: the first disjunct of {name}`OutputChoice`. -/
theorem OutputChoice.actual {permits : Bags.Ranked (List Value) → Prop} (output : Output) :
    OutputChoice permits output output := Or.inl rfl

/-- For every listed ranked result, choosing its concrete output is permitted. There is no
obligation on results outside the list. Proof sketch: the second disjunct supplies membership. -/
theorem OutputChoice.rows {permits : Bags.Ranked (List Value) → Prop}
    {alternatives : List (Bags.Ranked (List Value))} {result : Bags.Ranked (List Value)}
    (member : result ∈ alternatives) : OutputChoice permits (.oneOf alternatives) (.rows result) :=
  Or.inr ⟨result, member, rfl⟩

/-- For every predicate, sample and result that the predicate holds for, choosing the rows of
that result after an output {name}`Output.permitted` is permitted. Proof sketch: the second
disjunct with the result. -/
theorem OutputChoice.permitted {permits : Bags.Ranked (List Value) → Prop}
    {sample result : Bags.Ranked (List Value)} (holds : permits result) :
    OutputChoice permits (.permitted sample) (.rows result) :=
  Or.inr ⟨result, holds, rfl⟩

/-- For every predicate and outputs, a selected output that is not the actual output is the
output {name}`Output.rows` of some result: each observation that a choice adds is a result with
rows. Proof sketch: the second disjunct gives the result in each case. -/
theorem OutputChoice.rows_of_ne {permits : Bags.Ranked (List Value) → Prop}
    {actual selected : Output}
    (choice : OutputChoice permits actual selected) (other : selected ≠ actual) :
    ∃ result, selected = .rows result := by
  rcases choice with same | added
  · exact absurd same other
  · cases actual with
    | oneOf _ => obtain ⟨result, _, rfl⟩ := added; exact ⟨result, rfl⟩
    | permitted _ => obtain ⟨result, _, rfl⟩ := added; exact ⟨result, rfl⟩
    | done _ | rows _ | error _ | unmodeled _ => exact added.elim

end Belay.Sqlite
