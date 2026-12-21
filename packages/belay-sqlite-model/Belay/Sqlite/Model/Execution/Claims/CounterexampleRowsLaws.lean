module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! What the output of a query says about the results that SQLite may give for it
({name}`Belay.Sqlite.Model.Output.ofResults`): the output has rows exactly when there is at least one
result and each result has a row, has no rows exactly when there is at least one result and no
result has a row, and is never an error (ADR 0017, S4). -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every list of results {lit}`rs`, list {lit}`listed` whose members are the canonical forms
of the members of {lit}`rs` ({name}`Bags.Ranked.canon`) and property of a result: the claim that
{lit}`rs` has a member and that the canonical form of each member has the property is the claim
that {lit}`listed` has a member and that each member has the property. Proof sketch: the members
correspond, so the two claims are the same. -/
theorem Output.listed_iff (rs listed : List (Bags.Ranked (List Value)))
    (mem : ∀ x, x ∈ listed ↔ ∃ result ∈ rs, result.canon = x) (property : Bags.Ranked (List Value) → Prop) :
    (rs ≠ [] ∧ ∀ result ∈ rs, property result.canon) ↔ (listed ≠ [] ∧ ∀ result ∈ listed, property result) := by
  have same : listed = [] ↔ rs = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, mem, not_exists, not_and]
    exact ⟨fun h r m => h r.canon r m rfl, fun h x r m _ => h r m⟩
  refine and_congr (not_congr same.symm) ⟨fun h r m => ?_, fun h r m => h r.canon ((mem _).2 ⟨r, m, rfl⟩)⟩
  obtain ⟨source, inRs, rfl⟩ := (mem r).1 m
  exact h source inRs

/-- For every list of results {lit}`rs`, {name}`Output.ofResults` of it has rows
({name}`Output.hasRows`) exactly when {lit}`rs` is not empty and each result in it has a row: the
bag of all its rows ({name}`Bags.Ranked.toBag`) is not empty. With no result, the output is
{name}`Output.unmodeled`, which has no rows. Proof sketch: the output lists the canonical forms
of the results ({name}`Output.ofResults_listed`), which have the same rows
({name}`Bags.Ranked.toBag_canon`); one case for each shape of the list. -/
theorem Output.hasRows_ofResults (rs : List (Bags.Ranked (List Value))) :
    (Output.ofResults rs).hasRows permits = true ↔ rs ≠ [] ∧
        ∀ result ∈ rs, result.toBag.card ≠ 0 := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  have canonical := Output.listed_iff rs listed mem (·.toBag.card ≠ 0)
  simp only [Bags.Ranked.toBag_canon] at canonical
  rw [eq, canonical]
  match listed with
  | [] => simp [Output.hasRows_iff_returnsResult, Output.returnsResult]
  | [result] => simp [Output.hasRows_iff_returnsResult, Output.returnsResult]
  | first :: second :: rest => simp [Output.hasRows_iff_returnsResult, Output.returnsResult]

/-- For every list of results {lit}`rs`, {name}`Output.ofResults` of it has no rows
({name}`Output.hasNoRows`) exactly when {lit}`rs` is not empty and each result in it has no row:
the bag of all its rows ({name}`Bags.Ranked.toBag`) is empty. Proof sketch: as
{name}`Output.hasRows_ofResults`. -/
theorem Output.hasNoRows_ofResults (rs : List (Bags.Ranked (List Value))) :
    (Output.ofResults rs).hasNoRows permits = true ↔ rs ≠ [] ∧
        ∀ result ∈ rs, result.toBag.card = 0 := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  have canonical := Output.listed_iff rs listed mem (·.toBag.card = 0)
  simp only [Bags.Ranked.toBag_canon] at canonical
  rw [eq, canonical]
  match listed with
  | [] => simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]
  | [result] => simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]
  | first :: second :: rest => simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]

/-- For every list of results {lit}`rs` and every property {lit}`Q` of a ranked result:
{name}`Output.ofResults` of {lit}`rs` returns a result with {lit}`Q`
({name}`Output.returnsResult`) exactly when {lit}`rs` is not empty and the canonical form of each
result in it ({name}`Bags.Ranked.canon`) satisfies {lit}`Q`. With no result, the output is
{name}`Output.unmodeled`, which returns nothing. Proof sketch: the output lists the canonical
forms of the results ({name}`Output.ofResults_listed`); one case for each shape of the list. -/
theorem Output.returnsResult_ofResults (rs : List (Bags.Ranked (List Value))) (property : Bags.Ranked (List Value) → Prop) :
    (Output.ofResults rs).returnsResult permits property ↔ rs ≠ [] ∧
        ∀ result ∈ rs, property result.canon := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  rw [eq, Output.listed_iff rs listed mem]
  match listed with
  | [] => simp [Output.returnsResult]
  | [result] => simp [Output.returnsResult]
  | first :: second :: rest => simp [Output.returnsResult]

/-! When the output of a query has rows, has no rows, or is an error (ADR 0017, S4): in terms of
the source rows of the query, its run over them, and its one result
({name}`Belay.Sqlite.Model.Resolved.Query.results`). Every result that SQLite may give for a
query has as many rows as that one result, so the output has rows exactly when the one result has a
row. -/

/-- For every query, context and source rows, the output of the results that SQLite may give has
rows ({name}`Output.hasRows`) exactly when the one result of the query ({name}`Resolved.Query.results`)
has a row. Proof sketch: SQLite may give at least one result ({name}`Resolved.Query.possibleResults_ne_nil`),
and the bag of the rows of each result has as many rows as the one result
({name}`Resolved.Query.card_toBag_of_mem_possibleResults`). -/
theorem Output.hasRows_possibleResults (context : Resolved.EvalContext) (query : Resolved.Query)
    (rows : List (List Value)) :
    (Output.ofResults (query.possibleResults context rows)).hasRows permits = true ↔
        query.results context rows ≠ [] := by
  rw [Output.hasRows_ofResults]
  constructor
  · rintro ⟨nonempty, each⟩ none
    obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    apply each result member
    rw [Resolved.Query.card_toBag_of_mem_possibleResults member, none]
    rfl
  · intro nonempty
    refine ⟨Resolved.Query.possibleResults_ne_nil context query rows, fun result member => ?_⟩
    rw [Resolved.Query.card_toBag_of_mem_possibleResults member]
    exact fun zero => nonempty (List.eq_nil_of_length_eq_zero zero)

/-- For every query, context and source rows, the output of the results that SQLite may give has no
rows ({name}`Output.hasNoRows`) exactly when the one result of the query has no row. Proof sketch: as
{name}`Output.hasRows_possibleResults`. -/
theorem Output.hasNoRows_possibleResults (context : Resolved.EvalContext) (query : Resolved.Query)
    (rows : List (List Value)) :
    (Output.ofResults (query.possibleResults context rows)).hasNoRows permits = true ↔
        query.results context rows = [] := by
  rw [Output.hasNoRows_ofResults]
  constructor
  · rintro ⟨nonempty, each⟩
    obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    have card := Resolved.Query.card_toBag_of_mem_possibleResults member
    rw [each result member] at card
    exact List.eq_nil_of_length_eq_zero card.symm
  · intro empty
    refine ⟨Resolved.Query.possibleResults_ne_nil context query rows, fun result member => ?_⟩
    rw [Resolved.Query.card_toBag_of_mem_possibleResults member, empty]
    rfl

/-- For every query and statement data whose query has source rows {lit}`source` and a bound window
{lit}`bound`, and no permitted sample ({name}`Resolved.Query.permittedOn` gives none), the output of
the query has rows exactly when the run has no window mismatch, no
overflow and no failing function, and the one result of the bound query has a row.
Assume block dispatch. Proof sketch:
the three cases of an error give an error output, which has no rows; the last case is
{name}`Resolved.Query.outputOn_clean` and {name}`Output.hasRows_possibleResults`. -/
theorem Resolved.Query.outputOn_hasRows (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows) (bound : Resolved.Query)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn clock counters parameters database subqueries = none) :
    (query.outputOn clock counters parameters database subqueries).hasRows permits = true ↔
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false ∧
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false ∧
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault ≠ .must ∧
      bound.results (Resolved.statementContext clock counters parameters database subqueries) source.rows ≠ [] := by
  by_cases mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = true
  · rw [Resolved.Query.outputOn_mismatch query clock counters parameters database subqueries source
    branch found mismatch]
    simp [Output.hasRows_iff_returnsResult, Output.returnsResult, mismatch]
  have mismatch' : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false := by
    simpa using mismatch
  by_cases overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = true
  · rw [Resolved.Query.outputOn_overflow query clock counters parameters database subqueries source
    branch found mismatch' overflow]
    simp [Output.hasRows_iff_returnsResult, Output.returnsResult, mismatch', overflow]
  have overflow' : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false := by
    simpa using overflow
  by_cases fault : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault = .must
  · rw [Resolved.Query.outputOn_function query clock counters parameters database subqueries source
    branch found mismatch' overflow' fault]
    simp [Output.hasRows_iff_returnsResult, Output.returnsResult, mismatch', overflow', fault]
  rw [Resolved.Query.outputOn_clean query clock counters parameters database subqueries source bound
    branch found window mismatch' overflow' fault listed,
    Output.hasRows_possibleResults]
  simp [mismatch', overflow', fault]

/-- For every query and statement data whose query has source rows {lit}`source` and a bound window
{lit}`bound`, and no permitted sample ({name}`Resolved.Query.permittedOn` gives none), the output of
the query has no rows exactly when the run has no window mismatch, no
overflow and no failing function, and the one result of the bound query has no row.
Assume block dispatch. Proof sketch:
the three cases of an error give an error output, which is no output without rows; the last case is
{name}`Resolved.Query.outputOn_clean` and {name}`Output.hasNoRows_possibleResults`. -/
theorem Resolved.Query.outputOn_hasNoRows (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows) (bound : Resolved.Query)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn clock counters parameters database subqueries = none) :
    (query.outputOn clock counters parameters database subqueries).hasNoRows permits = true ↔
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false ∧
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false ∧
      (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault ≠ .must ∧
      bound.results (Resolved.statementContext clock counters parameters database subqueries) source.rows = [] := by
  by_cases mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = true
  · rw [Resolved.Query.outputOn_mismatch query clock counters parameters database subqueries source
    branch found mismatch]
    simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult, mismatch]
  have mismatch' : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false := by
    simpa using mismatch
  by_cases overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = true
  · rw [Resolved.Query.outputOn_overflow query clock counters parameters database subqueries source
    branch found mismatch' overflow]
    simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult, mismatch', overflow]
  have overflow' : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false := by
    simpa using overflow
  by_cases fault : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault = .must
  · rw [Resolved.Query.outputOn_function query clock counters parameters database subqueries source
    branch found mismatch' overflow' fault]
    simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult, mismatch', overflow', fault]
  rw [Resolved.Query.outputOn_clean query clock counters parameters database subqueries source bound
    branch found window mismatch' overflow' fault listed,
    Output.hasNoRows_possibleResults]
  simp [mismatch', overflow', fault]

/-! Row and error projections of query statement outputs. -/

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` and bound window {lit}`bound` exist, the output of its step has rows exactly when
all of these hold: the subqueries of the query are plain, the readiness check
({name}`Resolved.Query.readinessWith`) does not refuse the query, the meaning covers the
statement ({name}`Resolved.Query.coveredWith`) or its {lit}`DISTINCT` is settled
({name}`Resolved.Query.distinctSettled`), the run of the query has no window mismatch, no overflow
and no fault, and the one result of the bound query has a row. The
query must have no permitted output ({name}`Resolved.Query.permittedOn`). Assume block dispatch.
Proof sketch:
{name}`resolvedStepOutput_query` and {name}`Resolved.Query.outputOn_hasRows`; a check that does
not refuse gives a fault that is not {lit}`may` ({name}`Resolved.Query.readinessWith_ne_refused`);
a case split on the fault of the run then decides the test of
{name}`Resolved.Query.refusesDistinct`. -/
theorem resolvedStepOutput_query_hasRows (index : Nat) (connection : Connection) (parameters : List Value)
    (query bound : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (branch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).hasRows
        permits = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (connection.queryContext parameters query subqueries) source.rows ≠ [] := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
  rw [hrun]
  have context : Resolved.statementContext 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries =
      connection.queryContext parameters query subqueries := rfl
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.hasRows_iff_returnsResult, Output.returnsResult]
    · obtain ⟨-, runFault⟩ := Resolved.Query.readinessWith_ne_refused ready
      rw [context]
      have unmodeled : (Output.unmodeled unmodeledHere).hasRows permits = false := rfl
      by_cases settled : (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true
      all_goals cases fault : (query.run (connection.queryContext parameters query subqueries)
          source.rows).fault
      all_goals first
        | exact absurd fault runFault
        | simp_all [Resolved.Query.refusesDistinct_eq,
            Resolved.Query.outputOn_hasRows _ _ _ _ _ _ _ _ branch found window listed]
  · simp [plain, Output.hasRows_iff_returnsResult, Output.returnsResult]

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` and bound window {lit}`bound` exist, the output of its step has no rows exactly when
all of these hold: the subqueries of the query are plain, the readiness check
({name}`Resolved.Query.readinessWith`) does not refuse the query, the meaning covers the
statement ({name}`Resolved.Query.coveredWith`) or its {lit}`DISTINCT` is settled
({name}`Resolved.Query.distinctSettled`), the run of the query has no window mismatch, no overflow
and no fault, and the one result of the bound query has no row. The
query must have no permitted output ({name}`Resolved.Query.permittedOn`). Assume block dispatch.
Proof sketch:
{name}`resolvedStepOutput_query` and {name}`Resolved.Query.outputOn_hasNoRows`; a check that does
not refuse gives a fault that is not {lit}`may` ({name}`Resolved.Query.readinessWith_ne_refused`);
a case split on the fault of the run then decides the test of
{name}`Resolved.Query.refusesDistinct`. -/
theorem resolvedStepOutput_query_hasNoRows (index : Nat) (connection : Connection) (parameters : List Value)
    (query bound : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (branch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).hasNoRows
        permits = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (connection.queryContext parameters query subqueries) source.rows = [] := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
  rw [hrun]
  have context : Resolved.statementContext 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries =
      connection.queryContext parameters query subqueries := rfl
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.hasNoRows_iff_returnsResult, Output.returnsResult]
    · obtain ⟨-, runFault⟩ := Resolved.Query.readinessWith_ne_refused ready
      rw [context]
      have unmodeled : (Output.unmodeled unmodeledHere).hasNoRows permits = false := rfl
      by_cases settled : (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true
      all_goals cases fault : (query.run (connection.queryContext parameters query subqueries)
          source.rows).fault
      all_goals first
        | exact absurd fault runFault
        | simp_all [Resolved.Query.refusesDistinct_eq,
            Resolved.Query.outputOn_hasNoRows _ _ _ _ _ _ _ _ branch found window listed]
  · simp [plain, Output.hasNoRows_iff_returnsResult, Output.returnsResult]

end Belay.Sqlite.Model
