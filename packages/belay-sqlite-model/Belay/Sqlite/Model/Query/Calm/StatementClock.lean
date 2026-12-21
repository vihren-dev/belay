module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Whether no expression of the subqueries of a statement has a fallible call
({name}`Resolved.Expr.isFallibleCall`): SQLite may evaluate a subquery for rows that the model
does not reach, so the model does not describe a failure inside one. -/
def subqueriesPlain (subqueries : List Resolved.Query) : Bool :=
  subqueries.all (·.expressions.all (!·.any Resolved.Expr.isFallibleCall))

/-- The subqueries of a statement's query without the terms of its compound
({name}`Resolved.Compound.terms`): SQLite runs each term of the statement's compound once, as a
query, and the compound describes their failures ({lit}`Compound.ending`). Every subquery for
a query that is not a compound. -/
def Query.nestedSubqueries (query : Resolved.Query) (subqueries : List Resolved.Query) : List Resolved.Query :=
  match query.compound with
  | none => subqueries
  | some compound => (subqueries.zipIdx.filter fun (_, index) => !compound.terms.contains index).map (·.1)

end Belay.Sqlite.Model.Resolved
