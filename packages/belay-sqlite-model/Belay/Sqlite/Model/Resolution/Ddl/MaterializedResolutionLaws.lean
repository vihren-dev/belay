module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import all Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

/-! Catalog effects of CREATE TABLE AS SELECT. -/

namespace Belay.Sqlite.Model

/-- For all inputs to {name}`resolveCreateTableAs`, if the result without
its trace gives a statement and a catalog, one of these cases holds.

* The statement is a preparation error and the catalog is unchanged.
* The statement drops an empty list and the result is {name}`Catalog.drop`
  on the original catalog with that empty list.
* For some table, flags, source and nested queries, the statement is
  {lit}`CREATE TABLE AS SELECT` with these values, the given name and
  the original catalog length as its target position. The result is
  {name}`Catalog.createTableWithSequence` on the original catalog with
  that name and table. In the original catalog {name}`Catalog.find`
  finds no object at the name. The name passes the check that
  {name}`reservedName` is false. The table satisfies
  {name}`CatalogTable.supported` at the profile limits and its
  {name}`CatalogTable.autoIncrement` flag is false.

A restriction gives no such pair and requires nothing.
Proof sketch: inspect the name checks first, then the source resolution
and the schema check. Catalog lookup omits triggers. -/
theorem resolveCreateTableAs_cases {context : ResolveContext} {catalog after : Catalog}
    {name : Identifier} {query : Option Syntax.Subquery} {subqueries : List Syntax.Subquery}
    {conditional : Bool} {env : ReadEnvironment} {statement : Resolved.Statement}
    (found : (resolveCreateTableAs context catalog name query subqueries conditional env).drop =
      .ok (statement, after)) :
    (∃ error, statement = .prepareError error ∧ after = catalog) ∨
    (statement = .drop [] ∧ after = catalog.drop []) ∨
    (∃ table flags source nested,
      statement = .createTableAs catalog.length name table flags source nested ∧
      after = catalog.createTableWithSequence name table ∧
      catalog.find name = none ∧ reservedName name = false ∧
      table.supported context.profile.limits = true ∧ table.autoIncrement = false) := by
  unfold resolveCreateTableAs at found
  repeat' split at found
  all_goals first
    | (apply absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)); simp [CatalogObject.isTrigger_eq]; done)
    | (cases found; exact .inr (.inl ⟨rfl, rfl⟩))
    | (cases found; exact .inl ⟨_, rfl, rfl⟩)
    | (cases found; done)
    | skip
  simp only [resolveMaterializedSource, prepareError, restrict] at found
  repeat' split at found
  all_goals first
    | (cases found; exact .inl ⟨_, rfl, rfl⟩)
    | (cases found; done)
    | (cases found; right; right
       refine ⟨_, _, _, _, rfl, rfl, by assumption, ?_, ?_, rfl⟩
       · exact Bool.eq_false_iff.mpr (by assumption)
       · rename_i h; simpa using h)

end Belay.Sqlite.Model
