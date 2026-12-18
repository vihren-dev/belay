module

public import Belay.Sqlite.Model.Resolution.Select.SimpleQuery

public section

set_option doc.verso true

/-! The table query shared by correlated resolution and evaluation proofs. -/

namespace Belay.Sqlite.Model.Resolved

/-- The simple subquery of one table at a position: its only source is the table, it has the optional {lit}`WHERE`
expression, and its result columns are the given expressions. The rows of the outer query have {lit}`outer` cells, and
they come first in a row of the subquery, so the cells of the table start at position {lit}`outer`. With the width
{lit}`outer = 0` it is a top-level query of one table. -/
def Query.oneTable (table outer : Nat) (condition : Option Expr) (projections : List Expr) (names : List String) :
    Query :=
  { Query.simple [QuerySource.first table] condition (projections.map .scalar) names with outer }

/-- The single table supplies the inner cells after the outer bindings.
Proof sketch: expand the constructor, keeping the simple query opaque. -/
theorem Query.oneTable_eq (table outer : Nat) (condition : Option Expr) (projections : List Expr)
    (names : List String) :
    Query.oneTable table outer condition projections names =
      { Query.simple [QuerySource.first table] condition (projections.map .scalar) names with outer } := by rfl

end Belay.Sqlite.Model.Resolved
