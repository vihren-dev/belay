module

public import Belay.Sqlite.Model.Execution.Dispatch.InsertSelectExecutionsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Mutation.Writes.CopyInsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectExecutionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The effect and alternative executions of supported INSERT SELECT runs in every write mode. -/

namespace Belay.Sqlite.Model

/-- With any resolved INSERT SELECT and clock value, failure of the support check ends the step.
On success of that check each further production is modeled. The main effect gives either its
change count or returned rows and a published database, an unmodeled stop, or the primary error
and conflict transition. Each further execution uses its own effect and counts.
Proof sketch: without rules, readiness includes modeledness of the further productions. With
rules there are no further executions. Apply {name}`ranScriptStep_insertSelect` in either case. -/
theorem insertSelectReady_results {index target : Nat} {value : Int} {connection : Connection}
    {parameters : List Value} {cells : List Resolved.SourceCell} {query : Resolved.Query}
    {clauses : List Resolved.ConflictClause} {returning : List (Resolved.Expr × String)}
    {algorithm : Option ConflictAlgorithm} {subqueries : List Resolved.Query} {rules : Option Resolved.WriteRules} :
    let stmt := Resolved.Statement.insertSelect target cells query clauses returning algorithm subqueries rules
    let run := connection.state.statementRun value parameters stmt
    let eval := Resolved.statementContext value (connection.state.counters.view stmt.counterReads) parameters
      connection.state.database subqueries
    let output := insertSelectSuccessOutput eval returning
    let further := run.alternatives.map fun other =>
      StatementExecution.ofWriteEffect connection index other.counts (output other.counts other.keyRows) other.effect
    (if run.ready then ranScriptStep index parameters connection stmt (connection.resolveState.after stmt) value run
      (advanceRun index stmt connection.state run) else .ended unmodeledHere) =
      if run.ready then match run.effect with
        | .ok db => .continued (output run.counts run.keyRows) (connection.afterWrite db run.counts) further
        | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
          else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached run.counts) further
      else .ended unmodeledHere := by
  dsimp only
  split
  · rename_i ready
    apply ranScriptStep_insertSelect
    cases rules with
    | none =>
      apply runStatement_insertSelect_none_alternatives
      exact (Bool.and_eq_true_iff.1 ready).1
    | some work =>
      intro other member
      rw [SqlState.statementRun_alternatives _ _ _ _ _ (by rw [Resolved.Statement.fromQuery_eq])] at member
      contradiction
  · rfl

/-! INSERT from a query with RETURNING and no write programs. -/

/-- At any context, clock, index, connection and parameters, suppose resolution gives INSERT SELECT
without write programs and nonempty RETURNING. A missing clock or unknown counter ends the step.
The record transfer plan selects the source and cell conversions.
A missing table, absent or empty list of productions, a rowid mismatch on transfer,
or another failed support check ends it as unmodeled.
Each supported success returns normalized written rows and applies its database and counts.
An unmodeled main failure ends it. A modeled refusal gives the primary code and conflict transition.
Further productions return their own outputs and connections in source order.
Proof sketch: reduce the supported run with {name}`insertSelectReady_results` and distinguish the source productions. -/
@[step_rule] theorem runScriptStep_insertSelectReturning_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {cells : List Resolved.SourceCell} {query : Resolved.Query} {clauses : List Resolved.ConflictClause}
    {algorithm : Option ConflictAlgorithm} {subqueries : List Resolved.Query}
    {head : Resolved.Expr × String} {tail : List (Resolved.Expr × String)}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.insertSelect target cells query clauses (head :: tail) algorithm subqueries none, after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.insertSelect target cells query clauses (head :: tail) algorithm subqueries none
      match statementClock clock index stmt with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown stmt.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let db := connection.state.database
          match db.table target with
          | none => .ended unmodeledHere
          | some table =>
            let eval := Resolved.statementContext value (connection.state.counters.view stmt.counterReads) parameters db subqueries
            let plan := recordTransfer target cells query algorithm none db db table
            match plan.productions query eval db false with
            | none | some [] => .ended unmodeledHere
            | some (first :: others) =>
              let produce := insertSelectOutcome value eval db target table (plan.cells cells) clauses algorithm none subqueries.isEmpty
              let main := produce first
              let rest := others.map produce
              if main.ready && rest.all (fun other => other.ready && other.effect.isModeled) &&
                  insertSelectTransferReady plan.rowids main && Resolved.subqueriesPlain subqueries &&
                  Resolved.cellsReady eval [Resolved.fixedCells cells] &&
                  (LiteralData.upsertIndexReady connection.state.database.catalog target table clauses && upsertJsonReady clauses (head :: tail)) then
                let further := rest.map fun other => StatementExecution.ofWriteEffect connection index other.counts
                  (Output.bag (returnedRows eval (head :: tail) ((other.keyRows.getD []).map (·.values)))) other.effect
                match main.effect with
                | .ok database => .continued (Output.bag (returnedRows eval (head :: tail) ((main.keyRows.getD []).map (·.values)))) (connection.afterWrite database main.counts) further
                | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
                  else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached main.counts) further
              else .ended unmodeledHere := by
  let stmt := Resolved.Statement.insertSelect target cells query clauses (head :: tail) algorithm subqueries none
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  apply runScriptStep_of_clock_counter found
  intro value known
  dsimp only
  rw [same, insertSelectReady_results]
  simp only [SqlState.statementRun, known, Option.isNone_none, Bool.and_true, runStatement, insertSelectRun]
  cases located : connection.state.database.table target with
  | none => simp
  | some table =>
    dsimp only
    simp only [Resolved.Statement.collectsSource_cons, Bool.not_true]
    cases prods : (recordTransfer target cells query algorithm none connection.state.database
        connection.state.database table).productions query
        (Resolved.statementContext value (connection.state.counters.view stmt.counterReads)
          parameters connection.state.database subqueries) connection.state.database false with
    | none => simp
    | some list =>
      cases list with
      | nil => simp
      | cons first others =>
        simp only [Bool.true_or, Bool.and_true, ite_true, List.map_map, Function.comp_def, insertSelectSuccessOutput, List.isEmpty_cons, Bool.false_eq_true, ite_false]
        all_goals first | rfl | (split <;> rename_i condition <;> simp only [condition, ite_true, ite_false] <;> first | rfl | (split <;> rename_i eff <;> rw [eff]))

/-! The exact step of INSERT from a query without RETURNING columns or write rules. -/

/-- A missing clock or unknown counter ends the step. The record transfer plan selects the
source and cell conversions. An absent target, absent source productions, a rowid mismatch on
transfer or another failed support check ends it as unmodeled. Each source production executes
its rows in order.
The first gives the main execution. A success reports its change count and installs its database
and counters. An unmodeled main error ends the run. Each modeled error reports its primary code
and applies its counts and conflict algorithm to the reached database. Each further production has
its own output and connection in source order. Proof sketch: compute the main and further executions
with {name}`insertSelectReady_results`, then expose the table, productions and support checks. -/
@[step_rule] theorem runScriptStep_plainInsertSelect_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {cells : List Resolved.SourceCell} {query : Resolved.Query} {clauses : List Resolved.ConflictClause}
    {algorithm : Option ConflictAlgorithm} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.insertSelect target cells query clauses [] algorithm subqueries none, after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.insertSelect target cells query clauses [] algorithm subqueries none
      match statementClock clock index stmt with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown stmt.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let db := connection.state.database
          match db.table target with
          | none => .ended unmodeledHere
          | some table =>
            let eval := Resolved.statementContext value (connection.state.counters.view stmt.counterReads) parameters db subqueries
            let plan := recordTransfer target cells query algorithm none db db table
            match plan.productions query eval db (!Resolved.Statement.collectsSource target query subqueries [] none) with
            | none | some [] => .ended unmodeledHere
            | some (first :: others) =>
              let produce := insertSelectOutcome value eval db target table (plan.cells cells) clauses algorithm none subqueries.isEmpty
              let main := produce first
              let rest := others.map produce
              if main.ready && rest.all (fun other => other.ready && other.effect.isModeled) &&
                  insertSelectTransferReady plan.rowids main &&
                  Resolved.subqueriesPlain subqueries &&
                  Resolved.cellsReady eval [Resolved.fixedCells cells] &&
                  (LiteralData.upsertIndexReady connection.state.database.catalog target table clauses && upsertJsonReady clauses []) then
                let further := rest.map fun other => StatementExecution.ofWriteEffect connection index other.counts
                  (.done (other.counts.changes.getD 0)) other.effect
                match main.effect with
                | .ok database => .continued (.done (main.counts.changes.getD 0)) (connection.afterWrite database main.counts) further
                | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
                  else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached main.counts) further
              else .ended unmodeledHere := by
  let stmt := Resolved.Statement.insertSelect target cells query clauses [] algorithm subqueries none
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  apply runScriptStep_of_clock_counter found
  intro value known
  dsimp only
  rw [same, insertSelectReady_results]
  simp only [SqlState.statementRun, known, Option.isNone_none, Bool.and_true, runStatement, insertSelectRun]
  cases located : connection.state.database.table target with
  | none => simp
  | some table =>
    dsimp only
    obtain ⟨listings, prods⟩ := Exists.intro (p := fun outputs => (recordTransfer target cells query algorithm none connection.state.database
        connection.state.database table).productions query
        (Resolved.statementContext value (connection.state.counters.view stmt.counterReads)
          parameters connection.state.database subqueries) connection.state.database (!Resolved.Statement.collectsSource target query subqueries [] none) = outputs) _ rfl
    dsimp only [stmt] at prods
    simp only [prods]
    cases listings with
    | none => simp
    | some list =>
      cases list with
      | nil => simp
      | cons first others =>
        simp only [Bool.true_or, Bool.and_true, List.map_map, Function.comp_def, insertSelectSuccessOutput, List.isEmpty_nil, ite_true]

end Belay.Sqlite.Model
