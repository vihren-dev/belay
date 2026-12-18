module

public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Select.QueryExpressions
public import Belay.Sqlite.Model.Resolution.Write.StatementCounterReads
public import Belay.Sqlite.Model.Resolution.Write.StatementExpressions
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Resolution.Write.StatementCounterReads
import all Belay.Sqlite.Model.Resolution.Write.StatementExpressions

public section

set_option doc.verso true

/-! The expressions read by query statements. -/

namespace Belay.Sqlite.Model.Resolved

/-- A query statement lists the expressions of the outer query first, followed by
those of each subquery in order. With no subqueries only the outer list remains.
Proof sketch: unfold the query case of {name}`Statement.clockExpressions`. -/
theorem Statement.clockExpressions_query (query : Query) (subqueries : List Query) :
    (Statement.query query subqueries).clockExpressions =
      query.expressions ++ subqueries.flatMap Query.expressions := by
  rfl

/-- A stored value has no expression to evaluate. Proof sketch: use the value case. -/
theorem Cell.expression?_value (value : Value) : (Cell.value value).expression? = none := by rfl

/-- A statement reads no counters if no expression observes any counter.
Proof sketch: the filter rejects every candidate kind. -/
theorem Statement.counterReads_nil {statement : Statement}
    (free : ∀ expression ∈ statement.clockExpressions, ∀ kind,
      expression.any (Expr.readsCounterHere kind) = false) : statement.counterReads = [] := by
  unfold Statement.counterReads
  simp only [List.filter_eq_nil_iff, List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro kind _ expression member
  simp [free expression member kind]

/-- Neither form of a schema definition evaluates an expression that reads counters.
Proof sketch: both expression lists are empty. -/
theorem Statement.counterReads_definition {statement : Statement} (definition : statement.kind = .definition) :
    statement.counterReads = [] := by
  apply Statement.counterReads_nil
  rcases Statement.definition_cases definition with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp [Statement.clockExpressions]

/-- A preparation failure runs no expressions. Proof sketch: compute this statement arm. -/
theorem Statement.clockExpressions_prepareError (error : PrepareError) :
    (Statement.prepareError error).clockExpressions = [] := by rfl

/-- Preparation fails before any counter read. Proof sketch: there are no expressions to inspect. -/
theorem Statement.counterReads_prepareError (error : PrepareError) :
    (Statement.prepareError error).counterReads = [] := by
  apply Statement.counterReads_nil
  simp [Statement.clockExpressions_prepareError]

/-- CREATE TABLE evaluates no clock expressions. Proof sketch: compute the definition arm. -/
theorem Statement.clockExpressions_createTable (position : Nat) (name : Identifier) (table : CatalogTable) :
    (Statement.createTable position name table).clockExpressions = [] := by rfl

/-- CREATE INDEX evaluates no clock expressions. Proof sketch: compute the definition arm. -/
theorem Statement.clockExpressions_createIndex (position : Nat) (name : Identifier) (index : CatalogIndex) :
    (Statement.createIndex position name index).clockExpressions = [] := by rfl

/-- CREATE VIEW evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_createView :
    ∀ pos name view , (Statement.createView pos name view).clockExpressions = [] := by intros; rfl

/-- CREATE TRIGGER evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_createTrigger :
    ∀ pos name trigger , (Statement.createTrigger pos name trigger).clockExpressions = [] := by intros; rfl

/-- ADD COLUMN evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_addColumn :
    ∀ target column refuses , (Statement.addColumn target column refuses).clockExpressions = [] := by intros; rfl

/-- DROP without write rules evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_drop :
    ∀ positions , (Statement.drop positions none).clockExpressions = [] := by intros; rfl

/-- A catalog rewrite evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_rewrite :
    ∀ renamed , (Statement.rewrite renamed).clockExpressions = [] := by intros; rfl

/-- DROP COLUMN evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_dropColumn :
    ∀ target col stored , (Statement.dropColumn target col stored).clockExpressions = [] := by intros; rfl

/-- BEGIN evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_begin :
    Statement.begin.clockExpressions = [] := by rfl

/-- COMMIT evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_commit :
    Statement.commit.clockExpressions = [] := by rfl

/-- ROLLBACK evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_rollback :
    Statement.rollback.clockExpressions = [] := by rfl

/-- A settings change evaluates no clock expressions. Proof sketch: compute the statement arm. -/
theorem Statement.clockExpressions_setting :
    ∀ setting on , (Statement.setting setting on).clockExpressions = [] := by intros; rfl

/-- Copying source cells without conflicts, RETURNING or triggers reads only query expressions.
Proof sketch: mapped source cells have no independent expressions. -/
theorem Statement.clockExpressions_copy (target : Nat) (positions : List Nat) (q : Query) :
    (Statement.insertSelect target (positions.map SourceCell.source) q [] [] none [] none).clockExpressions =
      q.expressions := by
  simp [Statement.clockExpressions, List.filterMap_map, SourceCell.expression?, WriteRules.expressions,
    Function.comp_def]

end Belay.Sqlite.Model.Resolved
