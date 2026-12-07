import Belay.Sqlite.Model.Schema.Dispatch.NestedAgreement
import Belay.Sqlite.Model.Programs.Clock.SqlExecution
import Belay.Sqlite.Model.Programs.Scripts.SqlStateLaws
import Belay.Sqlite.Model.Schema.Columns.SqlLaws

set_option doc.verso true

/-! Schema-only proof laws for the full SQL executor. Keeping these guarded
conveniences separate leaves the statement and transaction semantics in one module. -/

namespace Belay.Sqlite.Model

/-- For every position and connection state, and every script of statements with values whose
statements are {name}`NoWrites` with {name}`ModeledDefinitions`, the script passes the
reached-statement support check, for every list of values of each statement, because
only writes and queries have a data check, and a query without a fallible call passes it. The proof inducts over the script and follows
each actual transition. -/
theorem supportedSqlFrom_noWrites (guard : NoWrites (script.map (·.1)))
    (modeled : ModeledDefinitions (script.map (·.1))) : supportedSqlFrom position script state = true := by
  induction script generalizing position state with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨statement, parameters⟩ := entry
    have first := guard statement (by simp)
    have firstModeled := modeled statement (by simp)
    have tail : NoWrites (rest.map (·.1)) := fun item member => guard item (by simp_all)
    have tailModeled : ModeledDefinitions (rest.map (·.1)) := fun item member => modeled item (by simp_all)
    have ready : (state.statementRun (state.clock position) parameters statement).ready = true := by
      cases statement with
      | query query subqueries =>
        obtain ⟨none, single, plain, noEach, single_select, reads, noSum⟩ : subqueries = []
          ∧
            query.distinct = none ∧
            (query.expressions.all fun x => !x.any Resolved.Expr.isFallibleCall) = true ∧
            query.sources.all (!·.source.isEach) = true ∧ query.compound = none ∧
            (Resolved.Statement.query query subqueries).counterReads = [] ∧ query.sumFree = true
              :=
          first.2.2 query subqueries rfl
        subst none
        have branch := Resolved.Query.nestedAnswer_nil query
          { Resolved.EvalContext.plain (state.clock position) with parameters, counters := {} }
          state.database none
        have fallback (ran) := branch ran rfl
        simp only [SqlState.statementRun, reads, Counters.view_nil, Counters.firstUnknown_nil,
          Option.isNone_none, Bool.and_true, runStatement, Resolved.Query.described,
            Resolved.Query.runOn,
          Resolved.statementContext_nil, Resolved.Query.readyWith, Resolved.Query.nestedSubqueries,
          fallback, single_select, Resolved.subqueriesPlain, List.all_nil,
            Bool.true_and]
        cases found : query.source { Resolved.EvalContext.plain (state.clock position) with parameters, counters := {} }
            state.database with
        | none => rfl
        | some source =>
          have clean := Resolved.source_fault_of_plain _ state.database none query.sources _ source noEach rfl found
          have overflow : query.overflowOn { Resolved.EvalContext.plain (state.clock position) with
              parameters, counters := {} } source.rows = some false := by
            cases window : query.bindWindow parameters with
            | none => simp [Resolved.Query.overflowOn, single_select, window]
            | some bound =>
              obtain ⟨_, _, shape⟩ := Resolved.Query.bindWindow_some parameters query bound window
              subst shape
              simp only [Resolved.Query.overflowOn, single_select, window]
              exact Resolved.Query.overflowOutcome_of_sumFree (by exact noSum) _
          have certain : (query.run { Resolved.EvalContext.plain (state.clock position) with
              parameters, counters := {} } source.rows).fault ≠ .may := by
            cases window : query.bindWindow parameters with
            | none => simp [Resolved.Query.run, single_select, window]
            | some bound =>
              obtain ⟨_, _, shape⟩ := Resolved.Query.bindWindow_some parameters query bound window
              have boundPlain : (bound.expressions.all fun x => !x.any Resolved.Expr.isFallibleCall)
                = true := by
                rw [shape]; exact plain
              by_cases must : bound.mustFail { Resolved.EvalContext.plain (state.clock position)
                with parameters, counters := {} }
                  source.rows = true <;>
                simp [Resolved.Query.run, single_select, window, Resolved.Query.mayFail_of_plain
                    { Resolved.EvalContext.plain (state.clock position) with parameters, counters :=
                      {} } (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
                    bound _ boundPlain, must]
          have settled : query.distinctSettled { Resolved.EvalContext.plain (state.clock position)
              with parameters, counters := {} } source.rows = true := by
            cases window : query.bindWindow parameters with
            | none => simp [Resolved.Query.distinctSettled, single_select, window]
            | some bound =>
              obtain ⟨_, _, shape⟩ := Resolved.Query.bindWindow_some parameters query bound window
              subst shape
              simp [Resolved.Query.distinctSettled, single_select, window,
                Resolved.Query.distinctRecordsCertain, single]
          dsimp only at overflow certain settled
          simp only [Option.map_some, Option.all_some, Resolved.Query.readinessWith, clean,
            overflow, Resolved.Query.refusesDistinct, settled, Bool.not_true, Bool.and_false,
            Bool.not_false, Bool.or_true, Bool.and_true]
          split
          · rename_i refused
            simp [certain] at refused
          · split <;> (try split) <;> decide
      | drop positions keys =>
        have none := first.2.1 positions keys rfl
        subst none
        simp [SqlState.statementRun, Resolved.Statement.counterReads, Resolved.Statement.clockExpressions, Resolved.WriteRules.expressions, runStatement, StatementRun.withKeys]
      | createTable | createView | createIndex | createTrigger | addColumn | rewrite | dropColumn | begin | commit | rollback | insert | upsert | insertSelect | update | delete
      | prepareError | setting =>
        simp_all [SqlState.statementRun, Resolved.Statement.counterReads, Resolved.Statement.clockExpressions, runStatement]
    have run : (state.statementRun (state.clock position) parameters statement).ready = true := ready
    simp only [supportedSqlFrom, run, Bool.true_and]
    cases advanceRun position statement state (state.statementRun (state.clock position) parameters statement) with
    | halt outcome => rfl
    | next next => exact ih tail tailModeled

/-- For every position and connection state, and every script of statements with values whose
statements are {name}`SchemaOnly` with {name}`ModeledDefinitions`, the script passes the
reached-statement support check, for every list of values of each statement. It
follows from {name}`supportedSqlFrom_noWrites`, because a schema-only script has
no writes. -/
theorem supportedSqlFrom_schemaOnly (guard : SchemaOnly (script.map (·.1)))
    (modeled : ModeledDefinitions (script.map (·.1))) : supportedSqlFrom position script state = true :=
  supportedSqlFrom_noWrites (fun statement member => by
    have first := guard statement member
    cases statement <;> simp_all) modeled

/-- For every clock value, counters, list of values, statement, database, reason and kept database: if
{name}`step` fails with the reason and the kept database, the kept database is the input database.
Proof sketch: every error branch of {name}`step` keeps its input. -/
theorem step_error_keeps {clock : Int} {counters : Counters} {parameters : List Value} {statement : Resolved.Statement}
    {database kept : Database} {reason : ExecutionError}
    (failed : step clock counters parameters statement database = .error (reason, kept)) : kept = database := by
  cases statement <;> simp only [step, dispatchedEffect, queryEffect] at failed
  all_goals (repeat' split at failed)
  all_goals first | (cases failed; rfl) | cases failed

/-- For every position, list of values and idle database, a guarded schema statement with the
values uses the primitive transition at the clock value 0 with the values: success continues with the result, and an error halts with the
error at the position over the input database. The proof splits on the statement, uses
the guard to exclude transaction control and literal-write constructors, and
{name}`step_error_keeps` for the database of an error. -/
theorem advance_schemaOnly
    (guard : SchemaOnly [statement]) :
    advance position statement parameters { database := database } =
      match step 0 {} parameters statement database with
      | .ok result => .next { database := result }
      | .error (reason, _) => .halt (.failure position reason database) := by
  have first := guard statement (by simp)
  have literal : literalStep 0 {} parameters statement database = step 0 {} parameters statement database := by
    cases statement <;> simp_all [literalStep, runStatement]
  have control : statement.isControl = false := by cases statement <;> simp_all [Resolved.Statement.isControl]
  have ordinary : advance position statement parameters { database := database } =
      ({ database := database } : SqlState).publish position (step 0 {} parameters statement database) := by
    cases statement <;> simp_all [advance, advanceRun, SqlState.statementRun, Resolved.Statement.counterReads,
      Resolved.Statement.clockExpressions, runStatement, advanceWith, Resolved.Statement.isControl]
  rw [ordinary]
  cases stepped : step 0 {} parameters statement database with
  | ok result => rfl
  | error failure =>
    obtain ⟨reason, kept⟩ := failure
    have same := step_error_keeps stepped
    subst same
    simp [SqlState.publish]

/-- For every idle starting database and position, appending a suffix to a prefix whose
statements are {name}`SchemaOnly`, each statement of both with any values, resumes at its next position after success and retains
its stopped error otherwise. The prefix cannot open a transaction. This law does
not describe transaction prefixes; their EOF pending state must be resumed with
its committed snapshot. The proof inducts over primitive schema transitions. -/
theorem runSqlFrom_schemaOnly_append (guard : SchemaOnly (initial.map (·.1))) :
    runSqlFrom position (initial ++ suffix) { database := database } =
      match runSqlFrom position initial { database := database } with
      | .success result => runSqlFrom (position + initial.length) suffix { database := result }
      | .failure index reason result => .failure index reason result
      | .pending persisted visible error => .pending persisted visible error := by
  induction initial generalizing database position with
  | nil => simp [runSqlFrom, SqlState.finish]
  | cons entry rest ih =>
    obtain ⟨statement, parameters⟩ := entry
    have first : SchemaOnly [statement] := fun item member => by
      simp only [List.mem_singleton] at member
      subst item
      exact guard statement (by simp)
    have tail : SchemaOnly (rest.map (·.1)) := fun item member => guard item (by simp_all)
    simp only [List.cons_append, runSqlFrom, advance_schemaOnly first]
    cases executed : step 0 {} parameters statement database with
    | error failure => rfl
    | ok result => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih tail (database := result) (position := position + 1))

/-!
```lean
example : Belay.Sqlite.Model.SchemaOnly [] := by
  intro statement member
  simp at member
example : ¬ Belay.Sqlite.Model.SchemaOnly [Belay.Sqlite.Model.Resolved.Statement.begin] := by
  intro guard
  exact absurd (guard .begin (by simp)) (by decide)
```
-/

end Belay.Sqlite.Model
