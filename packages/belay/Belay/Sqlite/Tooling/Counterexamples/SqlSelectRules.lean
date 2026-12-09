import Belay.Sqlite.Queries.Automation.SqlSelectRule
import Belay.Sqlite.Tooling.Counterexamples.SelectCatalogCheck
import Belay.Sqlite.Tooling.Counterexamples.SelectMeaningResult
import Belay.Sqlite.Programs.Claims.PermittedReadRule
import Belay.Sqlite.Programs.Claims.ReadyCatalogRule

set_option doc.verso true

/-! The built-in rules and evaluation laws of {lit}`sql_select`. Each registration is global, so every
file that imports the tactic has them. The phase rules turn a membership in the results of a query or in
the scanned rows of a table into facts; the evaluation laws ({lit}`sql_select_simp`) are proved equations
that the simplifier uses on these facts and on the goal. An equation that holds only by definition and
that exposes the evaluation of an expression is stated and proved as a theorem, because a definitional
step there makes the kernel unfold the evaluator, which can exceed its recursion depth. -/

namespace Belay.Sqlite.Select

attribute [sql_select_rule execution] Run.query_returns_catalog_rows Sql.check_query_catalog_rows
  Sql.check_query_catalog_rows_at

/- A ready query, with a listed or a permitted output: the goal becomes a goal over the meaning of
the query, which the meaning rules of the other phases read. The rules are tried in the order of
their names, so the catalog rule over the meaning applies only when the rules of listed results do
not. -/
attribute [sql_select_rule execution] Sql.check_query_meaning Sql.check_query_ready_catalog
  Sql.check_query_ready_catalog_sources Run.query_returns_ready_catalog

end Belay.Sqlite.Select
