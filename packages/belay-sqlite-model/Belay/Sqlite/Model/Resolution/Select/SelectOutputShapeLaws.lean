module

import all Belay.Sqlite.Model.Resolution.Select.StatementCatalogLaws
public import Belay.Sqlite.Model.Resolution.Select.StatementCatalogLaws

public section

set_option doc.verso true

/-! Recovering the SELECT clauses from a statement that represents a query. -/

namespace Belay.Sqlite.Model

/-- For every statement whose form {name}`Syntax.Statement.asQuery?` reads as a query, the
statement is a SELECT with some parts. Proof sketch: by the cases of the statement. -/
theorem Syntax.Statement.select_of_asQuery {statement : Syntax.Statement} (query : statement.asQuery?.isSome = true) :
    ∃ columns source joins filter groupBy orderBy limit offset subqueries having distinct compound,
      statement = .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound := by
  cases statement <;> simp [Syntax.Statement.asQuery?] at query
  simp only [select.injEq]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Belay.Sqlite.Model
