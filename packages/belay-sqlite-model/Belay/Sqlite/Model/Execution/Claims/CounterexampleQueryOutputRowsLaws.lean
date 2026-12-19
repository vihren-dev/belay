module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleOutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.StatementOutput

public section

set_option doc.verso true

/-! When the output of a query has rows, has no rows, or is an error (ADR 0017, S4): in terms of
the source rows of the query, its run over them, and its one result
({name}`Belay.Sqlite.Model.Resolved.Query.results`). Every result that SQLite may give for a
query has as many rows as that one result, so the output has rows exactly when the one result has a
row. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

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

end Belay.Sqlite.Model
