import Belay.Sqlite.Queries.Automation.SqlSelectRules

set_option doc.verso true

/-! The tactic {lit}`sql_listed` closes the premise of the execution rules of a query that its
statement has no permitted output: {lit}`query.permittedOn … = none`
({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn`). Such a statement lists the results of
its query, so its output is the list of the results. -/

namespace Belay.Sqlite.Select

/-- Close a goal {lit}`query.permittedOn clock counters parameters database subqueries initial =
none`. The tactic tries, in this order:

* a query without aggregates and without {lit}`DISTINCT`
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_plain`);
* a query that the meaning does not cover
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_not_covered`);
* a query whose certainty tests are true on every source rows: the tactic unfolds the tests with
  {lit}`simp` and the hypotheses of the goal
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listableOn`); for example
  {lit}`count(*)` over any rows;
* a query over a concrete database, by the kernel
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listable`).

The optional list names more {lit}`simp` lemmas, for example the definition of the query:
{lit}`sql_listed [myQuery]`. A query whose tests depend on the rows, for example a
{lit}`DISTINCT` query, needs {name}`Belay.Sqlite.Model.Resolved.Query.listableOn_of_ungrouped`
or another proof. -/
syntax (name := sqlListed) "sql_listed" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sql_listed) => `(tactic| sql_listed [])
  | `(tactic| sql_listed [$extra,*]) => `(tactic| first
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_plain rfl rfl
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_not_covered rfl
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listableOn fun _ _ => by
      simp [*, $extra,*, Belay.Sqlite.Model.Resolved.Query.listableOn_eq,
        Belay.Sqlite.Model.Resolved.Query.headTest, Belay.Sqlite.Model.Resolved.recordsTest,
        Belay.Sqlite.Model.Resolved.recordsTestOf, Belay.Sqlite.Model.Resolved.groupRecordTest,
        Belay.Sqlite.Model.Resolved.composedGroupTest, Belay.Sqlite.Model.Resolved.callTest,
        Belay.Sqlite.Model.Resolved.groupBlockTest, Belay.Sqlite.Model.Resolved.columnTest,
        Belay.Sqlite.Model.Resolved.termTest, Belay.Sqlite.Model.Resolved.havingTest,
        Belay.Sqlite.Model.Resolved.Query.groupCalls,
        Belay.Sqlite.Model.Resolved.Query.distinctRecordsCertain,
        Belay.Sqlite.Model.Resolved.Query.headCertain,
        Belay.Sqlite.Model.Resolved.recordsCertain, Belay.Sqlite.Model.Resolved.recordsCertainOf,
        Belay.Sqlite.Model.Resolved.groupRecordCertain,
        Belay.Sqlite.Model.Resolved.groupBlockCertain,
        Belay.Sqlite.Model.Resolved.columnCertain, Belay.Sqlite.Model.Resolved.termCertain,
        Belay.Sqlite.Model.Resolved.havingCertain, Belay.Sqlite.Model.Resolved.callCertain,
        Belay.Sqlite.Model.Resolved.keptEqual, Belay.Sqlite.Model.Resolved.readerCertain,
        Belay.Sqlite.Model.Resolved.Query.groupCallValues,
        Belay.Sqlite.Model.Certificates.CertaintyTest.withTest,
        Belay.Sqlite.Model.Resolved.CertaintyTest.readerStep,
        Belay.Sqlite.Model.Resolved.CertaintyTest.fixedStep,
        Belay.Sqlite.Model.Certificates.CertaintyTest.chain,
        Belay.Sqlite.Model.Certificates.CertaintyTest.det,
        Belay.Sqlite.Model.Certificates.CertaintyTest.mapOut,
        Belay.Sqlite.Model.Certificates.CertaintyTest.each,
        Belay.Sqlite.Model.Certificates.CertaintyTest.once,
        Belay.Sqlite.Model.Certificates.CertaintyTest.allMap,
        Belay.Sqlite.Model.Certificates.CertaintyTest.ofSameResults,
        Belay.Sqlite.Model.Certificates.CertaintyTest.pair,
        Belay.Sqlite.Model.Certificates.CertaintyTest.transport,
        Belay.Sqlite.Model.Certificates.CertaintyTest.keepInput,
        Belay.Sqlite.Model.Certificates.CertaintyTest.readBlock]; done
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listable (by decide +kernel))

end Belay.Sqlite.Select
