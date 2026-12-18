module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementNameLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SqlRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.ScriptRunPositionsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The SQL script run does not depend on the index at which it starts, when the
run has no clock or a clock that gives the same value at every index. The index reaches a
statement's step only through its clock value and the position of a failure
({name}`Belay.Sqlite.Model.Outcome.failure`), and a failure position reaches neither the output
nor the connection after the statement. The surface's runs have no clock, so a script that
follows another one runs as from index 0. -/

namespace Belay.Sqlite.Model

/-- For every state, position, effect and next state: if the effect's transition
({name}`SqlState.publish`) continues with the next state, the next state has the clock of the
state. Proof sketch: only an effect without an error continues, and it changes only the
database. -/
theorem SqlState.publish_clock {state next : SqlState} {position : Nat} {effect : Effect}
    (continued : state.publish position effect = .next next) : next.clock = state.clock := by
  cases effect with
  | ok database => simp only [SqlState.publish, SqlTransition.next.injEq] at continued; subst continued; rfl
  | error failure => simp [SqlState.publish] at continued

/-- For every position, statement, state, effect and next state: if the transition continues
with the next state, the next state has the clock of the state. Proof sketch: a transaction
statement changes only the database and the snapshot; every other statement continues through
{name}`SqlState.publish` ({name}`SqlState.publish_clock`). -/
theorem advanceWith_clock {position : Nat} {statement : Resolved.Statement} {state next : SqlState} {effect : Effect}
    (continued : advanceWith position statement state effect = .next next) : next.clock = state.clock := by
  cases statement <;> first
    | exact SqlState.publish_clock continued
    | (cases snapshot : state.snapshot <;> simp [advanceWith, snapshot] at continued <;> subst continued <;> rfl)

/-- For every position, statement, values, state and next state: if {name}`advance` continues
with the next state, the next state has the clock of the state. Proof sketch: the transition
before the counts continues with a state ({name}`advance_eq_next`), which has the clock
({name}`advanceWith_clock`); the counts change only the counters. -/
theorem advance_clock {position : Nat} {statement : Resolved.Statement} {parameters : List Value}
    {state next : SqlState} (continued : advance position statement parameters state = .next next) :
    next.clock = state.clock := by
  obtain ⟨transitioned, reached, same⟩ := advance_eq_next continued
  have clock := advanceWith_clock reached
  rw [same]
  exact clock

/-- For every connection, resolution state, position, statement and run, the connection after the
statement's transition ({name}`Connection.afterStep`) has the clock of the connection. Proof
sketch: a transition that continues keeps the clock ({name}`advanceWith_clock`), also with the
counts applied; after a halt, {name}`Connection.afterError` builds the state with the connection's
clock. -/
theorem Connection.afterStep_clock (connection : Connection) (after : ResolveState) (position : Nat)
    (statement : Resolved.Statement) (run : StatementRun) :
    (connection.afterStep after run.counts (advanceRun position statement connection.state run)).state.clock =
      connection.state.clock := by
  unfold advanceRun
  cases transition : advanceWith position statement connection.state run.effect with
  | next state => simpa [SqlTransition.counted, Connection.afterStep] using advanceWith_clock transition
  | halt outcome => cases outcome <;> rfl

/-- For every context, optional clock, index, connection, statement and list of values: if the
step with the values continues with an output and a next connection, the next connection has
the clock assignment of the connection, and the output does not end the run
({name}`Output.endsRun`). Proof sketch: {name}`runScriptStep_continued_spec` gives the output and
the connection as {name}`Connection.afterStep` of a transition ({name}`Connection.afterStep_clock`). -/
theorem runScriptStep_continued {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output} {others : List StatementExecution}
    (continued : runScriptStep context clock index connection statement parameters = .continued output next others) :
    next.state.clock = connection.state.clock ∧ output.endsRun = false := by
  obtain ⟨resolved, after, value, _, _, _, _, _, noStop, rfl, _⟩ := runScriptStep_continued_spec continued
  exact ⟨Connection.afterStep_clock .., noStop⟩

/-! The run of two scripts one after the other ({lit}`ScriptRun.lean`): the run of {lit}`p ++ q`
is the run of {lit}`p`, then the run of {lit}`q` from the connection that {lit}`p` left, unless
the run of {lit}`p` ends with {name}`Belay.Sqlite.Model.Output.unmodeled`. When the run has no
clock, or a clock that gives the same value at every index, the run of {lit}`q` is the same from
every index (the same-index run laws in this module), so it is the run of {lit}`q` on its own. -/

/-- For every context, optional clock, index, connection and statements with values, the
connection at the end of the run ({name}`runScriptFrom`) has the clock assignment of the
connection at its start. Proof sketch: induction on the statements; each step that continues
keeps the clock assignment ({name}`runScriptStep_continued`). -/
theorem runScriptFrom_clock (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (statements : List (Syntax.Statement × List Value)) :
    (runScriptFrom context clock index connection statements).connection.state.clock = connection.state.clock := by
  induction statements generalizing index connection with
  | nil => rfl
  | cons entry rest later =>
    simp only [runScriptFrom]
    split
    · rfl
    · rename_i output next others continued
      rw [later, (runScriptStep_continued continued).1]

/-- For every context, optional clock, two indexes, connection and statements with values: if
the clock, when the run has one, gives the same value at every index, the run from the first
index is the run from the second. Proof sketch: induction on the statements; each step is the
same at both indexes ({name}`runScriptStep_index`). -/
theorem runScriptFrom_index (context : ResolveContext) (clock : Option Clock) (first second : Nat)
    (connection : Connection) (statements : List (Syntax.Statement × List Value))
    (constant : ∀ assignment ∈ clock, ∀ one other, assignment one = assignment other) :
    runScriptFrom context clock first connection statements =
      runScriptFrom context clock second connection statements := by
  induction statements generalizing first second connection with
  | nil => rfl
  | cons entry rest later =>
    obtain ⟨statement, parameters⟩ := entry
    simp only [runScriptFrom, runScriptStep_index context clock first second connection statement parameters
      (fun assignment member => constant assignment member _ _)]
    split
    · rfl
    · rw [later (first + 1) (second + 1)]

/-- Whether the run ended at a statement that the model does not describe: one of its outputs
ends the run ({name}`Output.endsRun`). For example, {assert}`!({ outputs := [], connection :=
{ state := { database := {} } } } : ScriptRun).ended`. -/
def ScriptRun.ended (run : ScriptRun) : Bool := run.outputs.any Output.endsRun

/-- The run, then the later run from the connection at its end, unless the run ended
({name}`ScriptRun.ended`): the outputs of both, and the later run's connection. -/
def ScriptRun.andThen (run : ScriptRun) (later : Connection → ScriptRun) : ScriptRun :=
  if run.ended then run
  else
    let next := later run.connection
    { outputs := run.outputs ++ next.outputs, connection := next.connection }

/-- For every context, optional clock, index, connection and statements with values {lit}`p`
and {lit}`q`: the run of {lit}`p ++ q` from the index is the run of {lit}`p`, then
({name}`ScriptRun.andThen`) the run of {lit}`q` from the index after {lit}`p`, on the connection
that {lit}`p` left, with the same clock. When the run of {lit}`p` ends with
{name}`Output.unmodeled`, it is the run of {lit}`p` alone. Proof sketch: induction on {lit}`p`;
a step that continues gives an output that does not end the run
({name}`runScriptStep_continued`), so the run after it ends exactly when the rest does. -/
theorem runScriptFrom_append (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (p q : List (Syntax.Statement × List Value)) :
    runScriptFrom context clock index connection (p ++ q) =
      (runScriptFrom context clock index connection p).andThen
        (runScriptFrom context clock (index + p.length) · q) := by
  induction p generalizing index connection with
  | nil => simp [runScriptFrom, ScriptRun.andThen, ScriptRun.ended]
  | cons entry rest later =>
    simp only [List.cons_append, runScriptFrom]
    split
    · simp [ScriptRun.andThen, ScriptRun.ended, Output.endsRun]
    · rename_i output next others continued
      have quiet := (runScriptStep_continued continued).2
      rw [later (index + 1) next]
      simp only [ScriptRun.andThen, ScriptRun.ended, List.any_cons, quiet, Bool.false_or, List.length_cons,
        Nat.add_assoc, Nat.add_comm 1 rest.length]
      split <;> rfl

/-- For every context, optional clock, index, connection and statements with values {lit}`p`
and {lit}`q`: if the clock, when the run has one, gives the same value at every index, the run
of {lit}`p ++ q` from the index is the run of {lit}`p`, then ({name}`ScriptRun.andThen`) the run
of {lit}`q` from index 0 with the same clock, on the connection that {lit}`p` left. A run
without a clock satisfies the hypothesis. Proof sketch: {name}`runScriptFrom_append`, and the
run of {lit}`q` does not depend on its index ({name}`runScriptFrom_index`). -/
theorem runScriptFrom_append_constant (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : Connection) (p q : List (Syntax.Statement × List Value))
    (constant : ∀ assignment ∈ clock, ∀ one other, assignment one = assignment other) :
    runScriptFrom context clock index connection (p ++ q) =
      (runScriptFrom context clock index connection p).andThen (runScriptFrom context clock 0 · q) := by
  rw [runScriptFrom_append]
  simp only [ScriptRun.andThen]
  split
  · rfl
  · rw [runScriptFrom_index context clock (index + p.length) 0 _ q constant]

/-! The script-level unique-names rule of resolution: a successful resolution of a script keeps the
folded names of the catalog unique, by induction with {lit}`resolveStatement_namesUnique`. -/

/-- For every context and script, suppose the folded names of tables, views and indexes
are jointly unique in the starting catalog. If the script resolves successfully,
these names are jointly unique in the resulting catalog. Trigger names are excluded.

Proof sketch: induct on the script and apply {name}`resolveStatement_namesUnique`
to each statement. -/
theorem resolve_namesUnique (context : ResolveContext) (catalog after : Catalog)
    (script : List Syntax.Statement) (statements : List Resolved.Statement)
    (unique : catalog.NamesUnique)
    (ok : resolve context catalog script = .resolved statements after) : after.NamesUnique := by
  have general : ∀ (script : List Syntax.Statement) index (state final : ResolveState) statements,
      state.NamesUnique → resolveFrom context index state script = .ok (statements, final) →
      final.NamesUnique := by
    intro script
    induction script with
    | nil => intro index state final statements unique ok; cases ok; exact unique
    | cons statement rest ih =>
      intro index state final statements unique ok
      simp only [resolveFrom, bind, Except.bind] at ok
      split at ok <;> try contradiction
      rename_i first hfirst
      split at ok <;> try contradiction
      rename_i later hlater
      cases ok
      exact ih _ _ _ _ (resolveStatement_namesUnique _ _ _ _ _ unique hfirst) hlater
  unfold resolve at ok
  split at ok <;> try contradiction
  rename_i result hresult
  cases ok
  exact (general _ _ _ _ _ (ResolveState.initial_namesUnique _ unique) hresult).current

/-! The resolution state after a script: the fold of {name}`Belay.Sqlite.Model.ResolveState.after`
over its resolved statements, from {name}`Belay.Sqlite.Model.resolveStatement_certificate`.
{lit}`CatalogAgreement` uses it for the catalog of a script. -/

/-- For every context, script, index and state with a successful resolution, the final
state is the fold of {name}`ResolveState.after` over the resolved statements. Proof
sketch: induction on the script with {name}`resolveStatement_certificate`. -/
theorem resolveFrom_after (context : ResolveContext) :
    ∀ (script : List Syntax.Statement) (index : Nat) (state final : ResolveState)
      (resolved : List Resolved.Statement),
      resolveFrom context index state script = .ok (resolved, final) →
      final = resolved.foldl ResolveState.after state
  | [], index, state, final, resolved, ok => by
    simp only [resolveFrom] at ok
    cases ok
    rfl
  | statement :: rest, index, state, final, resolved, ok => by
    simp only [resolveFrom, bind, Except.bind] at ok
    split at ok
    · cases ok
    · rename_i head next headOk
      split at ok
      · cases ok
      · rename_i later restOk
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        have head := (resolveStatement_certificate context state next statement head headOk).after
        have tail := resolveFrom_after context rest (index + 1) next later.2 later.1 restOk
        rw [List.foldl_cons, ← head]
        exact tail

/-- For every context, catalog and script with a successful resolution, the resulting
catalog is the catalog of the fold of {name}`ResolveState.after` over the resolved
statements from the catalog outside a transaction, with the profile's settings of foreign keys
and recursive triggers.
Proof sketch: unfold {name}`resolve`; a restriction contradicts the premise, and a resolution
is the state of {name}`resolveFrom_after` from position zero outside a transaction. -/
theorem resolve_after (context : ResolveContext) (catalog next : Catalog) (script : List Syntax.Statement)
    (resolved : List Resolved.Statement) (ok : resolve context catalog script = .resolved resolved next) :
    next = (resolved.foldl ResolveState.after (ResolveState.initial context.profile catalog)).catalog := by
  unfold resolve at ok
  split at ok
  · rename_i result found
    cases ok
    rw [resolveFrom_after context script 0 _ _ _ found]
  · cases ok

end Belay.Sqlite.Model
