module

public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The statement theorem for every admitted execution of a statement (ADR 0019, D4,
ADR 0022, D3 and ADR 0037). A statement can have more than one execution if it
consumes the rows of a query. An INSERT without rules has the effect of an error or
an upsert of known rows. CREATE TABLE AS SELECT can assign different rowids to
the new rows. Its preservation law must cover every such assignment. -/

namespace Belay.Sqlite.Model

variable {property : Database → Prop} {condition : StatementCondition}

/-- For every read function, property and condition: suppose the own run of every statement satisfies the
property whenever its input database has the property and its actual inputs meet the condition.
If the condition of an INSERT from a query without rules gives the condition of each upsert
of known rows with the same target, clauses, algorithm and subqueries, at the same clock, counters,
parameters, database and read image, and each effect of CREATE TABLE AS SELECT preserves
the property under the condition, the statement theorem holds for
every admitted execution ({name}`StatementKeeps`). The compatibility premise receives the raw
readiness implication for that upsert, so conditions that require readiness can transport it.
Proof sketch: a statement with one execution is its
own run ({lit}`runStatement_alternatives`). Use the materialization premise directly for
CREATE TABLE AS SELECT. Each remaining INSERT execution is an error that keeps the
database, which satisfies the property because the database has it, or the effect of such an upsert
({lit}`runStatement_insertSelect_none_effects`), which the own-run theorem covers. -/
theorem StatementKeeps.ofOwnRun {read : Database → Database}
    (own : ∀ (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
      (database : Database), property database → condition clock counters parameters statement database →
        (runStatement clock counters parameters statement database none (read database)).effect.Satisfies property)
    (compatible : ∀ (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (cells : List Resolved.SourceCell) (source : Resolved.Query)
      (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
      (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query)
      (literals : List (List Resolved.Cell)) (database : Database),
      ((runStatement clock counters parameters (.insertSelect target cells source clauses returning algorithm subqueries none) database none (read database)).ready = true →
        (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none) database none (read database)).ready = true) →
      condition clock counters parameters (.insertSelect target cells source clauses returning algorithm subqueries none) database →
        condition clock counters parameters (.upsert target literals clauses returning algorithm subqueries none) database)
    (materialized : ∀ clock counters parameters target name table flexible query subqueries database,
      property database →
      condition clock counters parameters (.createTableAs target name table flexible query subqueries) database →
      ∀ effect ∈ (runStatement clock counters parameters (.createTableAs target name table flexible query subqueries)
        database none (read database)).effects, effect.Satisfies property) :
    StatementKeeps property condition read := by
  intro clock counters parameters statement database holds met effect member
  by_cases single : statement.fromQuery = false
  · simp only [StatementRun.effects, runStatement_alternatives (sourceImage := read database) clock counters parameters statement database none single,
      List.map_nil, List.mem_singleton] at member
    exact member ▸ own clock counters parameters statement database holds met
  · rcases Resolved.Statement.fromQuery_form (by simpa using single) with
      ⟨target, cells, source, clauses, returning, algorithm, subqueries, rfl⟩ |
      ⟨target, name, table, flexible, query, subqueries, rfl⟩
    · rcases runStatement_insertSelect_none_effects (sourceImage := read database) clock counters parameters target cells source clauses returning algorithm
        subqueries database effect member with ⟨_, rfl⟩ | ⟨literals, rfl, readyUpsert⟩
      · exact Effect.satisfies_of_database holds rfl
      · exact own clock counters parameters _ database holds (compatible clock counters parameters target cells source clauses returning algorithm
          subqueries literals database readyUpsert met)
    · exact materialized clock counters parameters target name table flexible query subqueries database
        holds met effect member

end Belay.Sqlite.Model
