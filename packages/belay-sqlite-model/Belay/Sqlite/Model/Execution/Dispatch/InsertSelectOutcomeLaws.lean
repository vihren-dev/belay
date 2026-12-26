module

import Belay.Sqlite.Model.Mutation.Writes.InsertConsumerLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Mutation.Exec
public import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertSuccessLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The effect of one production of INSERT from a query (ADR 0019, D4; ADR 0022): the helper laws
that {lit}`InsertSelectLaws` uses to reduce the run of the statement to runs that the laws already
know. A failure of the query ends the statement with an error that keeps the database, and the
other cells are known values, so the outcome of a production is an upsert of known rows or such an
error. The laws of a statement with rules ({lit}`runStatement_insertSelect_some`) are here too: their
outcome is a write of the row engine or such an error. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every rules, clock value, target, work, database, flag, algorithm and failure, the effect of
{name}`rowsKeys` with a failure is the effect without it, or an error that keeps the database: the
failure of the query ends the statement with the input database after rows that all succeed, and
changes nothing else. Proof sketch: unfold {name}`rowsKeys`; only the case of a failure after a
successful run differs, and {name}`keyRun` of that case has the input database. -/
theorem rowsKeys_effect_failure (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork)
    (database : Database) (plain : Bool) (algorithm : Option ConflictAlgorithm) (failure : Option ExecutionError) :
    (rowsKeys rules clock target work database plain algorithm failure).effect =
        (rowsKeys rules clock target work database plain algorithm).effect ∨
      ∃ reason, (rowsKeys rules clock target work database plain algorithm failure).effect = .error (reason, database) := by
  unfold rowsKeys
  dsimp only
  cases failure with
  | none => exact .inl rfl
  | some reason =>
    cases automaticWork database (rules.frame clock algorithm) work
        (runRows database.catalog (rules.links database.catalog) (rules.depth + 1) (rules.frame clock algorithm) work) with
    | error _ => exact .inl rfl
    | ok state => exact .inr ⟨reason, rfl⟩


/-- For every read image, clock value, counters, parameters, target, clauses, {lit}`RETURNING` list, algorithm,
subqueries, database, table at the target and rows of values, the effect of an upsert of the rows
as known values ({name}`Resolved.Cell.value`) is the effect of the summary of its steps, and the upsert is
ready when the steps are ready, the subqueries are plain and the clauses and the {lit}`RETURNING` list
need no JSON check. Proof sketch: unfold the run; the rows in the context are the values
({name}`Resolved.rowsAt_values`) and known values are ready ({name}`cellsReady_values`). -/
theorem runStatement_upsert_values (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) (database : Database) (table : Table)
    (found : database.table target = some table) (values : List (List Value)) :
    let context := Resolved.statementContext clock counters parameters sourceImage subqueries
    let steps := LiteralData.upsertSteps context (database.keys target table)
      (database.catalog.writePolicy target table.shape algorithm) clauses table values
    (runStatement clock counters parameters
        (.upsert target (values.map (·.map Resolved.Cell.value)) clauses returning algorithm subqueries none) database none sourceImage).effect =
      (match LiteralData.upsertSummary table steps with
        | .ok (result, _) => .ok (database.setRows target result.rows)
        | .error (reason, reached, _) => .error (reason, database.setRows target reached.rows)) ∧
    (runStatement clock counters parameters
        (.upsert target (values.map (·.map Resolved.Cell.value)) clauses returning algorithm subqueries none) database none sourceImage).ready =
      (LiteralData.upsertReady (database.keys target table) table clauses values steps && Resolved.subqueriesPlain subqueries &&
        (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning)) := by
  refine ⟨?_, ?_⟩ <;> simp only [runStatement, found, Resolved.rowsAt_values, StatementRun.withKeys, Option.map_none,
    cellsReady_values, Bool.and_true] <;> first | done | rfl

/-- For every read image, clock value, counters, parameters, target, cells, clauses, {lit}`RETURNING` list,
algorithm, subqueries, database, table at the target, flag and production, the outcome of one
production ({name}`insertSelectOutcome`) without rules has an effect that is an error that keeps the
database, or the effect of an upsert of known rows ({name}`Resolved.Cell.value`) into the target with
the same clauses, algorithm and subqueries. In the second case, the upsert is ready when the outcome
is, its subqueries are plain and its {lit}`RETURNING` list and clauses need no JSON check. The rows are
the rows of the production, stored for the columns. Proof sketch: the rows give the same steps and
summary as the upsert ({name}`runStatement_upsert_values`), and the effect differs only by the failure of
the production after rows that all succeed, which keeps the database. -/
theorem insertSelectOutcome_cases (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (cells : List Resolved.SourceCell) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (database : Database) (table : Table) (found : database.table target = some table)
    (plain : Bool) (production : SourceProduction) :
    (∃ reason, (insertSelectOutcome clock (Resolved.statementContext clock counters parameters sourceImage subqueries) database
        target table cells clauses algorithm none plain production).effect = .error (reason, database)) ∨
    ∃ literals : List (List Resolved.Cell),
      (insertSelectOutcome clock (Resolved.statementContext clock counters parameters sourceImage subqueries) database target
        table cells clauses algorithm none plain production).effect =
      (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none)
        database none sourceImage).effect ∧
      ((insertSelectOutcome clock (Resolved.statementContext clock counters parameters sourceImage subqueries) database target
          table cells clauses algorithm none plain production).ready = true → Resolved.subqueriesPlain subqueries = true →
        (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning) = true →
        (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none)
          database none sourceImage).ready = true) := by
  have values := runStatement_upsert_values (sourceImage := sourceImage) clock counters parameters target clauses returning algorithm subqueries database
    table found (insertSelectRows (Resolved.statementContext clock counters parameters sourceImage subqueries)
      table.shape.columns cells production.rows)
  have ready : (insertSelectOutcome clock (Resolved.statementContext clock counters parameters sourceImage subqueries) database
      target table cells clauses algorithm none plain production).ready = true → Resolved.subqueriesPlain subqueries = true →
      (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning) = true →
      (runStatement clock counters parameters (.upsert target ((insertSelectRows
        (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns cells
        production.rows).map (·.map Resolved.Cell.value)) clauses returning algorithm subqueries none) database none sourceImage).ready = true := by
    intro outcome plainSubqueries json
    rw [values.2, plainSubqueries, json, Bool.and_true, Bool.and_true]
    simpa only [insertSelectOutcome, LiteralData.insertStream_eq, StatementRun.withKeys, Option.map_none] using outcome
  have effect := values.1
  simp only [insertSelectOutcome, LiteralData.insertStream_eq, StatementRun.withKeys, Option.map_none] at ready ⊢
  cases summary : LiteralData.upsertSummary table (LiteralData.upsertSteps
      (Resolved.statementContext clock counters parameters sourceImage subqueries) (database.keys target table)
      (database.catalog.writePolicy target table.shape algorithm) clauses table
      (insertSelectRows (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns cells
        production.rows)) with
  | error pair => simp only [summary] at effect ⊢; exact .inr ⟨_, effect.symm, ready⟩
  | ok pair =>
    simp only [summary] at effect ready ⊢
    cases failure : production.failure with
    | none => simp only [Option.map_none]; exact .inr ⟨_, effect.symm, ready⟩
    | some reason => simp only [Option.map_some]; exact .inl ⟨reason.toError, rfl⟩

/-- For every read image, clock value, counters, parameters, target, cells, query, clauses, {lit}`RETURNING` list,
algorithm, subqueries, rules and database, the effect of INSERT from a query with rules is an error that
keeps the database, or the effect of a write of the row engine ({name}`rowsKeys`) of an INSERT work
({name}`RowWork.insert`) of some rows, policy and flags, with the clauses of the INSERT. It states nothing
about the alternative executions. Proof sketch: unfold the run; a missing table or production is an error
that keeps the database; otherwise the effect is that of {name}`insertKeys` with the failure of the
production, and {name}`rowsKeys_effect_failure` removes the failure. -/
theorem runStatement_insertSelect_some (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (cells : List Resolved.SourceCell) (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (rules : Resolved.WriteRules) (database : Database) :
    (∃ reason, (runStatement clock counters parameters
        (.insertSelect target cells query clauses returning algorithm subqueries (some rules)) database none sourceImage).effect =
      .error (reason, database)) ∨
    ∃ (values : List (List Value)) (policy : Resolved.ConflictPolicy) (multi plain : Bool)
      (conflict : Option ConflictAlgorithm),
      (runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries (some rules))
          database none sourceImage).effect =
        (rowsKeys rules clock target (.insert target values policy clauses multi true) database plain conflict).effect := by
  rw [show runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries
    (some rules)) database none sourceImage = insertSelectRun clock counters parameters target cells query clauses returning algorithm subqueries
    (some rules) database sourceImage from rfl]
  unfold insertSelectRun
  cases found : database.table target with
  | none => exact .inl ⟨.unmodeled, rfl⟩
  | some table =>
    dsimp only
    cases productions : (recordTransfer target cells query algorithm (some rules) database sourceImage table).productions query
          (Resolved.statementContext clock counters parameters sourceImage subqueries) sourceImage
        (!Resolved.Statement.collectsSource target query subqueries returning (some rules)) with
    | none => exact .inl ⟨.unmodeled, rfl⟩
    | some list =>
      cases list with
      | nil => exact .inl ⟨.unmodeled, rfl⟩
      | cons first others =>
        dsimp only
        simp only [insertSelectOutcome, LiteralData.insertStream_eq, StatementRun.withKeys, Option.map_some]
        rcases rowsKeys_effect_failure rules clock target _ database subqueries.isEmpty algorithm (first.failure.map SourceFailure.toError) with same | ⟨reason, kept⟩
        · exact .inr ⟨_, _, _, _, _, same⟩
        · exact .inl ⟨reason, kept⟩

/-- For every read image, property and parameters of INSERT from a query with rules and database: if the database has
the property, and every write of the row engine ({name}`rowsKeys`) of the rules for an INSERT work into the target has an
effect that satisfies it ({name}`Effect.Satisfies`), then the effect of the INSERT satisfies it.
Proof sketch: {name}`runStatement_insertSelect_some`. -/
theorem runStatement_insertSelect_some_satisfies {property : Database → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (rules : Resolved.WriteRules) {database : Database} (holds : property database)
    (writes : ∀ (values : List (List Value)) (policy : Resolved.ConflictPolicy) (multi plain : Bool)
      (conflict : Option ConflictAlgorithm),
      (rowsKeys rules clock target (.insert target values policy clauses multi true) database plain conflict).effect.Satisfies
        property) :
    (runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries (some rules))
      database none sourceImage).effect.Satisfies property := by
  rcases runStatement_insertSelect_some (sourceImage := sourceImage) clock counters parameters target cells query clauses returning algorithm subqueries
    rules database with ⟨_, kept⟩ | ⟨values, policy, multi, plain, conflict, same⟩
  · rw [kept]; exact Effect.satisfies_of_database holds rfl
  · rw [same]; exact writes values policy multi plain conflict

/-! The run of INSERT from a query, reduced to runs that the laws already know (ADR 0019, D4; ADR 0022).
Without rules, the effect of the run is that of an upsert of the rows of the query written as known values
({lit}`runStatement_insertSelect_none`), or an error that keeps the database. With rules, it is that of a write
of the row engine, or an error that keeps the database ({lit}`runStatement_insertSelect_some`). So each law that
holds for the effect of an upsert, and for an error that keeps the database, holds for INSERT from a query. -/

/-- For every read image, clock value, counters, parameters, target, cells, query, clauses, {lit}`RETURNING`
list, algorithm, subqueries and database, each admitted execution of INSERT from a query without
rules ({name}`StatementRun.effects`) has an effect that is an error that keeps the database, or the
effect of an upsert of known rows ({name}`Resolved.Cell.value`) into the same target with the same
clauses, algorithm and subqueries, and then the upsert is ready when the INSERT is. The rows are
the rows of one production of the query, stored for the columns. Proof sketch: unfold the run; a
missing table or production is an error that keeps the database; otherwise each execution is the
outcome of one production, and {name}`insertSelectOutcome_cases` gives its effect, with the readiness
of the outcome taken from the readiness of the INSERT. -/
theorem runStatement_insertSelect_none_effects (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (database : Database) :
    ∀ effect ∈ (runStatement clock counters parameters
        (.insertSelect target cells query clauses returning algorithm subqueries none) database none sourceImage).effects,
      (∃ reason, effect = .error (reason, database)) ∨
      ∃ literals : List (List Resolved.Cell),
        effect = (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none)
          database none sourceImage).effect ∧
        ((runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries none)
          database none sourceImage).ready = true →
        (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none)
          database none sourceImage).ready = true) := by
  rw [show runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries none)
    database none sourceImage = insertSelectRun clock counters parameters target cells query clauses returning algorithm subqueries none database sourceImage from rfl]
  unfold insertSelectRun
  cases found : database.table target with
  | none =>
    intro effect member
    simp only [StatementRun.effects, List.map_nil, List.mem_singleton] at member
    exact .inl ⟨.unmodeled, member⟩
  | some table =>
    dsimp only
    cases productions : (recordTransfer target cells query algorithm none database sourceImage table).productions query
          (Resolved.statementContext clock counters parameters sourceImage subqueries) sourceImage
        (!Resolved.Statement.collectsSource target query subqueries returning none) with
    | none =>
      intro effect member
      simp only [StatementRun.effects, List.map_nil, List.mem_singleton] at member
      exact .inl ⟨.unmodeled, member⟩
    | some list =>
      cases list with
      | nil =>
        intro effect member
        simp only [StatementRun.effects, List.map_nil, List.mem_singleton] at member
        exact .inl ⟨.unmodeled, member⟩
      | cons first others =>
        dsimp only
        intro effect member
        simp only [StatementRun.effects, Option.isNone_none, ite_true, List.map_map, List.mem_cons, List.mem_map,
          Function.comp] at member
        rcases member with rfl | ⟨p, mem, rfl⟩
        · rcases insertSelectOutcome_cases (sourceImage := sourceImage) clock counters parameters target
            ((recordTransfer target cells query algorithm none database sourceImage table).cells cells) clauses returning algorithm subqueries
            database table found subqueries.isEmpty first with kept | ⟨literals, same, imp⟩
          · exact .inl kept
          · refine .inr ⟨literals, same, fun ready => ?_⟩
            simp only [Bool.and_eq_true] at ready
            obtain ⟨⟨⟨⟨⟨⟨mainReady, _⟩, _⟩, _⟩, plainSub⟩, _⟩, json⟩ := ready
            exact imp mainReady plainSub (Bool.and_eq_true_iff.mpr json)
        · rcases insertSelectOutcome_cases (sourceImage := sourceImage) clock counters parameters target
            ((recordTransfer target cells query algorithm none database sourceImage table).cells cells) clauses returning algorithm subqueries
            database table found subqueries.isEmpty p with kept | ⟨literals, same, imp⟩
          · exact .inl kept
          · refine .inr ⟨literals, same, fun ready => ?_⟩
            simp only [Bool.and_eq_true] at ready
            obtain ⟨⟨⟨⟨⟨⟨_, restReady⟩, _⟩, _⟩, plainSub⟩, _⟩, json⟩ := ready
            exact imp (Bool.and_eq_true_iff.1 (List.all_eq_true.1 restReady _ (List.mem_map_of_mem mem))).1 plainSub (Bool.and_eq_true_iff.mpr json)

/-- For every read image, clock value, counters, parameters, target, cells, query, clauses, {lit}`RETURNING`
list, algorithm, subqueries and database, the effect of INSERT from a query without rules is an error
that keeps the database, or the effect of an upsert of known rows ({name}`Resolved.Cell.value`) into
the same target with the same clauses, algorithm and subqueries, and then the upsert is ready when
the INSERT is. It is {name}`runStatement_insertSelect_none_effects` for the model's own execution.
Proof sketch: specialize the all-effects theorem to the run's own effect. -/
theorem runStatement_insertSelect_none (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (cells : List Resolved.SourceCell) (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (database : Database) :
    (∃ reason, (runStatement clock counters parameters
        (.insertSelect target cells query clauses returning algorithm subqueries none) database none sourceImage).effect =
      .error (reason, database)) ∨
    ∃ literals : List (List Resolved.Cell),
      (runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries none)
          database none sourceImage).effect =
        (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none)
          database none sourceImage).effect ∧
      ((runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries none)
          database none sourceImage).ready = true →
        (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none)
          database none sourceImage).ready = true) :=
  runStatement_insertSelect_none_effects clock counters parameters target cells query clauses returning algorithm subqueries
    database _ (StatementRun.effect_mem_effects _)

/-- For every read image, property, parameters of INSERT from a query without rules and database: if the database has the
property, and the effect of an upsert of every list of known rows ({name}`Resolved.Cell.value`) with the same
target, clauses, algorithm and subqueries satisfies it ({name}`Effect.Satisfies`), then the effect of the INSERT
satisfies it. Proof sketch: {name}`runStatement_insertSelect_none`; an error that keeps the database satisfies
the property when the database has it. -/
theorem runStatement_insertSelect_none_satisfies {property : Database → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) {database : Database} (holds : property database)
    (upserts : ∀ literals : List (List Resolved.Cell), (runStatement clock counters parameters
      (.upsert target literals clauses returning algorithm subqueries none) database none sourceImage).effect.Satisfies property) :
    (runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies property := by
  rcases runStatement_insertSelect_none (sourceImage := sourceImage) clock counters parameters target cells query clauses returning algorithm subqueries
    database with ⟨_, kept⟩ | ⟨literals, same, _⟩
  · rw [kept]; exact Effect.satisfies_of_database holds rfl
  · rw [same]; exact upserts literals

/-- For any read image, the same as {name}`runStatement_insertSelect_none_satisfies` for a law that needs the run to be
ready: the effect of the upsert is only required to satisfy the property when the upsert is ready, and
the INSERT is ready only when the upsert is. Proof sketch: split the run into an unchanged
database or an equivalent upsert and transfer readiness in the second case. -/
theorem runStatement_insertSelect_none_satisfies_ready {property : Database → Prop} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) {database : Database} (holds : property database)
    (ready : (runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries
      none) database none sourceImage).ready = true)
    (upserts : ∀ literals : List (List Resolved.Cell), (runStatement clock counters parameters
      (.upsert target literals clauses returning algorithm subqueries none) database none sourceImage).ready = true →
      (runStatement clock counters parameters
        (.upsert target literals clauses returning algorithm subqueries none) database none sourceImage).effect.Satisfies property) :
    (runStatement clock counters parameters (.insertSelect target cells query clauses returning algorithm subqueries none)
      database none sourceImage).effect.Satisfies property := by
  rcases runStatement_insertSelect_none (sourceImage := sourceImage) clock counters parameters target cells query clauses returning algorithm subqueries
    database with ⟨_, kept⟩ | ⟨literals, same, readyUpsert⟩
  · rw [kept]; exact Effect.satisfies_of_database holds rfl
  · rw [same]; exact upserts literals (readyUpsert ready)

/-! The success of INSERT from a query (ADR 0017, S6). {lit}`runStatement_insertSelect_none_effects` says
what a run can do: fail and keep the database, or write like an upsert. This module gives the other
direction for a statement without rules (no trigger, no foreign-key check): when the query has one certain
production without a fault, and the rows it hands over meet every constraint of the target, then no
execution of the statement fails, the statement is described by the model, and its result is the target
with those rows appended. -/

/-- For every table and reached rows of an upsert whose summary succeeds, the rows written by the steps
({name}`LiteralData.upsertWritten`) are the written rows of the summary. Proof sketch: induction on the
steps; a successful summary has a successful result at every step. -/
theorem LiteralData.upsertWritten_of_summary (table : Table) :
    ∀ (steps : List LiteralData.UpsertStep) {final : Table} {written : List Row},
      LiteralData.upsertSummary table steps = .ok (final, written) → LiteralData.upsertWritten steps = written
  | steps, _, _, summary => by
    unfold LiteralData.upsertWritten
    exact LiteralData.writtenRows_of_summary table steps summary

/-- For every clock, evaluation context, database, target position, table, INSERT cells,
conflict clauses, algorithm, subquery flag and list of input rows, consider the outcome of
this production with no source failure and no write rules. If the projected cells meet
{name}`InsertFits` and every conflict assignment addresses a target column, the outcome
succeeds with only the target rows replaced by those of {name}`LiteralData.inserted`,
is ready, and records exactly the appended rows as its written rows. The claim is about
one production, so it applies to both the model's run and each alternative scan.
Proof sketch: the constraints make the upsert summary succeed. Its inserted rows give
the effect, its readiness checks, and the written suffix. -/
theorem insertSelectOutcome_fits (clock : Int) (ctx : Resolved.EvalContext) (database : Database)
    (target : Nat) (table : Table) (cells : List Resolved.SourceCell) (clauses : List Resolved.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (plain : Bool) (rows : List (List Value))
    (fits : InsertFits (database.keys target table) table (insertSelectRows ctx table.shape.columns cells rows))
    (clauseColumns : clauses.all (fun clause => match clause.action with
      | .nothing => true
      | .update assignments _ => assignments.all fun (position, _) => (table.shape.columns[position]?).isSome) = true) :
    let outcome := insertSelectOutcome clock ctx database target table cells clauses algorithm none plain ⟨rows, none⟩
    let inserted := LiteralData.inserted table (insertSelectRows ctx table.shape.columns cells rows)
    outcome.effect = .ok (database.setRows target inserted.rows) ∧ outcome.ready = true ∧
      outcome.keyRows = some (inserted.rows.drop table.rows.length) := by
  dsimp only
  have passes : LiteralData.constraints (database.keys target table) (LiteralData.inserted table (insertSelectRows
      ctx table.shape.columns cells rows)) = true := by
    exact fits.constraints
  have summary := LiteralData.upsertSummary_inserted ctx
    (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses table _ fits.aliasFree
    passes fits.rowidsDistinct
  obtain ⟨added, appended⟩ := LiteralData.inserted_rows_prefix table (insertSelectRows
    ctx table.shape.columns cells rows)
  have tableOk : LiteralData.constraints (database.keys target table) table = true :=
    LiteralData.constraints_of_appended (LiteralData.shape_inserted _ _) appended passes
  have readyRun : LiteralData.upsertReady (database.keys target table) table clauses
      (insertSelectRows ctx
        table.shape.columns cells rows)
      (LiteralData.upsertSteps ctx
        (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses table
        (insertSelectRows ctx
          table.shape.columns cells rows)) = true := by
    have bounded := LiteralData.upsertBounded_inserted
      ctx (database.keys target table)
      (database.catalog.writePolicy target table.shape algorithm) clauses table _ fits.aliasFree passes
      fits.rowidsDistinct fits.rowidsBounded
    simp only [LiteralData.upsertReady_eq, Bool.and_eq_true]
    exact ⟨⟨⟨⟨tableOk, fits.aliasInteger⟩, by simpa using fits.stored⟩, clauseColumns⟩, bounded⟩
  have written := LiteralData.upsertWritten_of_summary table _ summary
  simp [insertSelectOutcome, LiteralData.insertStream_eq, summary, StatementRun.withKeys, readyRun, written]


end Belay.Sqlite.Model
