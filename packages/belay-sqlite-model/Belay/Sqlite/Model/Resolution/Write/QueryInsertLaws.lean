module

import all Belay.Sqlite.Model.Resolution.Write.QueryInsert
public import Belay.Sqlite.Model.Resolution.Write.QueryInsert

public section

set_option doc.verso true

/-! A query insert without rules has the corresponding resolved fields. -/

namespace Belay.Sqlite.Model

/-- For every statement that is an INSERT from a query without rules
({name}`Resolved.Statement.fromQuery`), the statement has the form of INSERT from a query with no rules.
Proof sketch: a case split on the statement; only that form is true. -/
theorem Resolved.Statement.fromQuery_form {statement : Resolved.Statement} (query : statement.fromQuery = true) :
    ∃ (target : Nat) (cells : List Resolved.SourceCell) (source : Resolved.Query) (clauses : List Resolved.ConflictClause)
      (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
      (subqueries : List Resolved.Query),
      statement = .insertSelect target cells source clauses returning algorithm subqueries none := by
  cases statement with
  | insertSelect target cells source clauses returning algorithm subqueries rules =>
    cases rules with
    | none => exact ⟨target, cells, source, clauses, returning, algorithm, subqueries, rfl⟩
    | some _ => simp [Resolved.Statement.fromQuery] at query
  | _ => simp [Resolved.Statement.fromQuery] at query

/-- A query insert without rules admits the query execution path.
Proof sketch: the flag is true by definition on this statement form. -/
theorem Resolved.Statement.fromQuery_insertSelect (target : Nat) (cells : List Resolved.SourceCell)
    (source : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) :
    (Resolved.Statement.insertSelect target cells source clauses returning algorithm subqueries none).fromQuery =
      true := by rfl

/-- Only INSERT SELECT without write rules uses plain query dispatch.
Proof sketch: inspect the statement and any supplied rules. -/
theorem Resolved.Statement.fromQuery_eq (statement : Resolved.Statement) :
    statement.fromQuery = match statement with
    | .insertSelect _ _ _ _ _ _ _ none => true
    | _ => false := by
  cases statement <;> try rfl
  case insertSelect rules => cases rules <;> rfl

end Belay.Sqlite.Model
