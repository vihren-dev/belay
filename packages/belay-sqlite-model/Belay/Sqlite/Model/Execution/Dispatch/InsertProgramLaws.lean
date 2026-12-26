module

public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
import Belay.Sqlite.Model.Mutation.Writes.CopyInsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectExecutionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Exact steps of INSERT on a table with foreign-key or trigger programs. -/

namespace Belay.Sqlite.Model

/-- For any context, clock, index, connection and parameters, suppose the statement resolves to this
INSERT with write rules and nonempty RETURNING columns. A missing clock or unknown counter ends the step. A missing target or failed support check of
the rows, expressions or write programs ends it as unmodeled. A successful program installs its database,
applies its counts and returns its normalized RETURNING rows. An unmodeled error ends the step. Other errors return
their primary code and update the connection according to the conflict algorithm. There are no further
executions. Proof sketch: apply {name}`runScriptStep_of_single_write` and evaluate the write program at the target table. -/
@[step_rule] theorem runScriptStep_insertReturningWithRules_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {rows : List (List Resolved.Cell)}
    {head : Resolved.Expr × String} {tail : List (Resolved.Expr × String)}
    {subqueries : List Resolved.Query} {rules : Resolved.WriteRules}
    (found : resolveStatement context connection.resolveState statement = .ok (.insert target rows (head :: tail) subqueries (some rules), after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.insert target rows (head :: tail) subqueries (some rules)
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
            let values := Resolved.rowsAt eval table.shape.columns rows
            let result := insertKeys rules value target (db.catalog.writePolicy target table.shape none) [] values db subqueries.isEmpty
            if LiteralData.insertReady (db.keys target table) table values (LiteralData.inserted table values) &&
                Resolved.subqueriesPlain subqueries && Resolved.cellsReady eval rows &&
                !(returningExpressions (head :: tail)).any (·.any Resolved.Expr.isFallibleCall) && result.ready then
              match result.effect with
              | .ok database => .continued (Output.bag (returnedRows eval (head :: tail) (result.written.map (·.values))))
                (connection.afterWrite database result.counts) []
              | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
                else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached result.counts) []
            else .ended unmodeledHere := by
  apply runScriptStep_of_single_write found (by rw [Resolved.Statement.isControl_eq])
    (by rw [Resolved.Statement.fromQuery_eq]) (fun _ _ _ => rfl) (fun _ _ _ h => nomatch h)
  intro value
  cases located : connection.state.database.table target <;> simp only [runStatement, located] <;> rfl

/-! The INSERT step with resolved foreign-key or trigger programs and no RETURNING. -/

/-- For any context, clock, index, connection and parameters, suppose the statement resolves to an INSERT
of literal rows with write rules and no RETURNING columns. An absent clock or unknown counter ends the step with its reason. A missing target,
unsupported input or unsupported write program ends it as unmodeled. When the write programs
succeed, the step installs their database, applies their counts and reports their changes.
An unmodeled program error ends the step. Every other error reports its primary code and
applies its counts and conflict algorithm to the reached database. There are no further
executions. Proof sketch: apply {name}`runScriptStep_of_single_write` and evaluate {name}`insertKeys` at the target table. -/
@[step_rule] theorem runScriptStep_insertWithRules_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {rows : List (List Resolved.Cell)} {subqueries : List Resolved.Query} {rules : Resolved.WriteRules}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.insert target rows [] subqueries (some rules), after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.insert target rows [] subqueries (some rules)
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
            let values := Resolved.rowsAt eval table.shape.columns rows
            let result := insertKeys rules value target (db.catalog.writePolicy target table.shape none) [] values db subqueries.isEmpty
            if LiteralData.insertReady (db.keys target table) table values (LiteralData.inserted table values) &&
                Resolved.subqueriesPlain subqueries && Resolved.cellsReady eval rows && result.ready then
              match result.effect with
              | .ok database => .continued (.done (result.counts.changes.getD 0)) (connection.afterWrite database result.counts) []
              | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
                else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached result.counts) []
            else .ended unmodeledHere := by
  apply runScriptStep_of_single_write found (by rw [Resolved.Statement.isControl_eq])
    (by rw [Resolved.Statement.fromQuery_eq]) (fun _ _ _ => rfl) (fun _ _ _ h => nomatch h)
  intro value
  cases located : connection.state.database.table target with
  | none => simp only [runStatement, located]; rfl
  | some table =>
    simp only [runStatement, located, StatementRun.withKeys, Option.map_some, Resolved.returningExpressions_nil, List.any_nil, Bool.not_false, Bool.and_true]
    rfl

/-! INSERT from a query with write programs. -/

/-- At any context, clock, index, connection and parameters, suppose resolution gives INSERT SELECT
with write programs and no RETURNING. A missing clock or unknown counter ends the step.
The record transfer plan selects the source and cell conversions.
A missing table, anything other than one production, a rowid mismatch on transfer,
or another failed support check ends it as unmodeled.
Each supported success returns its direct change count and applies its database and counts.
An unmodeled main failure ends it. A modeled refusal gives the primary code and conflict transition.
There are no further executions.
Proof sketch: reduce the supported run with {name}`insertSelectReady_results` and distinguish the source productions. -/
@[step_rule] theorem runScriptStep_insertSelectWithRules_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {cells : List Resolved.SourceCell} {query : Resolved.Query} {clauses : List Resolved.ConflictClause}
    {algorithm : Option ConflictAlgorithm} {subqueries : List Resolved.Query}
    {rules : Resolved.WriteRules}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.insertSelect target cells query clauses [] algorithm subqueries (some rules), after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.insertSelect target cells query clauses [] algorithm subqueries (some rules)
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
            let plan := recordTransfer target cells query algorithm (some rules) db db table
            match plan.productions query eval db (!Resolved.Statement.collectsSource target query subqueries [] (some rules)) with
            | none | some [] | some (_ :: _ :: _) => .ended unmodeledHere
            | some [first] =>
              let produce := insertSelectOutcome value eval db target table (plan.cells cells) clauses algorithm (some rules) subqueries.isEmpty
              let main := produce first
              if main.ready && insertSelectTransferReady plan.rowids main && Resolved.subqueriesPlain subqueries &&
                  Resolved.cellsReady eval [Resolved.fixedCells cells] &&
                  (LiteralData.upsertIndexReady connection.state.database.catalog target table clauses && upsertJsonReady clauses []) then
                match main.effect with
                | .ok database => .continued (.done (main.counts.changes.getD 0)) (connection.afterWrite database main.counts) []
                | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
                  else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached main.counts) []
              else .ended unmodeledHere := by
  let stmt := Resolved.Statement.insertSelect target cells query clauses [] algorithm subqueries (some rules)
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
    obtain ⟨listings, prods⟩ := Exists.intro (p := fun outputs => (recordTransfer target cells query algorithm (some rules) connection.state.database
        connection.state.database table).productions query
        (Resolved.statementContext value (connection.state.counters.view stmt.counterReads)
          parameters connection.state.database subqueries) connection.state.database (!Resolved.Statement.collectsSource target query subqueries [] (some rules)) = outputs) _ rfl
    dsimp only [stmt] at prods
    simp only [prods]
    cases listings with
    | none => simp
    | some list =>
      cases list with
      | nil => simp
      | cons first others =>
        cases others <;> simp only [Option.isNone_some, Bool.false_or, Bool.and_true, List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_and, List.map_nil, List.all_nil, ite_false, Bool.false_eq_true, insertSelectSuccessOutput, List.isEmpty_nil, ite_true]
        all_goals first | rfl | (split <;> rename_i condition <;> simp only [condition, ite_true, ite_false] <;> first | rfl | (split <;> rename_i eff <;> rw [eff]))

/-- At any context, clock, index, connection and parameters, suppose resolution gives INSERT SELECT
with write programs and nonempty RETURNING. A missing clock or unknown counter ends the step.
The record transfer plan selects the source and cell conversions.
A missing table, anything other than one production, a rowid mismatch on transfer,
or another failed support check ends it as unmodeled.
Each supported success returns normalized written rows and applies its database and counts.
An unmodeled main failure ends it. A modeled refusal gives the primary code and conflict transition.
There are no further executions.
Proof sketch: reduce the supported run with {name}`insertSelectReady_results` and distinguish the source productions. -/
@[step_rule] theorem runScriptStep_insertSelectReturningWithRules_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {cells : List Resolved.SourceCell} {query : Resolved.Query} {clauses : List Resolved.ConflictClause}
    {algorithm : Option ConflictAlgorithm} {subqueries : List Resolved.Query}
    {head : Resolved.Expr × String} {tail : List (Resolved.Expr × String)}
    {rules : Resolved.WriteRules}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.insertSelect target cells query clauses (head :: tail) algorithm subqueries (some rules), after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.insertSelect target cells query clauses (head :: tail) algorithm subqueries (some rules)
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
            let plan := recordTransfer target cells query algorithm (some rules) db db table
            match plan.productions query eval db false with
            | none | some [] | some (_ :: _ :: _) => .ended unmodeledHere
            | some [first] =>
              let produce := insertSelectOutcome value eval db target table (plan.cells cells) clauses algorithm (some rules) subqueries.isEmpty
              let main := produce first
              if main.ready && insertSelectTransferReady plan.rowids main && Resolved.subqueriesPlain subqueries &&
                  Resolved.cellsReady eval [Resolved.fixedCells cells] &&
                  (LiteralData.upsertIndexReady connection.state.database.catalog target table clauses && upsertJsonReady clauses (head :: tail)) then
                match main.effect with
                | .ok database => .continued (Output.bag (returnedRows eval (head :: tail) ((main.keyRows.getD []).map (·.values)))) (connection.afterWrite database main.counts) []
                | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
                  else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached main.counts) []
              else .ended unmodeledHere := by
  let stmt := Resolved.Statement.insertSelect target cells query clauses (head :: tail) algorithm subqueries (some rules)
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
    cases prods : (recordTransfer target cells query algorithm (some rules) connection.state.database
        connection.state.database table).productions query
        (Resolved.statementContext value (connection.state.counters.view stmt.counterReads)
          parameters connection.state.database subqueries) connection.state.database false with
    | none => simp
    | some list =>
      cases list with
      | nil => simp
      | cons first others =>
        cases others <;> simp only [Option.isNone_some, Bool.false_or, Bool.and_true, List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_and, List.map_nil, List.all_nil, ite_false, Bool.false_eq_true, insertSelectSuccessOutput, List.isEmpty_cons, Bool.false_eq_true, ite_false]
        all_goals first | rfl | (split <;> rename_i condition <;> simp only [condition, ite_true, ite_false] <;> first | rfl | (split <;> rename_i eff <;> rw [eff]))

end Belay.Sqlite.Model
