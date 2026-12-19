module

import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Query.Eval.QueryLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.InsertSelectSource
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.InsertSelectSource
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryResults

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- For every context and input, a query without ORDER BY does not prescribe a total
order. Proof sketch: the first test requires an ordering term. -/
theorem Query.totallyOrdered_of_unordered {query : Query} (context : EvalContext)
    (rows : List (List Value)) (unordered : query.orderBy = []) :
    query.totallyOrdered context rows = false := by
  simp [Query.totallyOrdered, unordered]

/-- For every context and input, a query without DISTINCT needs no choice of a
representative record. Proof sketch: the absent collations branch returns true. -/
theorem Query.distinctRecordsCertain_of_none {query : Query} (context : EvalContext)
    (rows : List (List Value)) (plain : query.distinct = none) :
    query.distinctRecordsCertain context rows = true := by
  simp [Query.distinctRecordsCertain, plain]

/-- For every context, input and certificate, a nonaggregate query cannot report
aggregate overflow. Proof sketch: the aggregate flag guards all group checks. -/
theorem Query.fails_of_nonaggregate {query : Query} (context : EvalContext)
    (rows : List (List Value)) (plain : query.aggregate = false) (certificate : BlockCertificate := {}) :
    query.fails context rows certificate = false := by
  simp [Query.fails, plain]

/-- Every table contributes the values of its rows in scan order to a plain source.
Proof sketch: unfold the projection from stored rows. -/
theorem sourceRows_eq (table : Table) : sourceRows table = table.scanRows.map Row.values := by rfl

/-- For every table with a rowid alias at a position, whose rows all have their alias cell equal to their rowid
({name}`Table.RowsAliased`), and every row of the table as a source row ({name}`sourceRows`): the cell at the position
is an integer. Proof sketch: the source row is the values of a row of the table (the scan order permutes the rows,
{name}`Table.scanRows_perm`), and the alias cell of that row is its rowid. -/
theorem sourceRows_alias_cell (table : Table) (position : Nat) (alias : table.shape.rowidAlias = some position)
    (aliased : table.RowsAliased) (row : List Value) (member : row ∈ sourceRows table) :
    ∃ number : Int, row.getD position .null = .integer number := by
  obtain ⟨found, inScan, rfl⟩ := List.mem_map.mp member
  have inRows := table.scanRows_perm.subset inScan
  have aliasedRow := (Table.RowsAliased_iff_forall table).mp aliased found inRows
  have cell := (Row.Aliased_iff _ _).mp aliasedRow position alias
  exact ⟨found.rowid, by simp [List.getD_eq_getElem?_getD, cell]⟩

end Belay.Sqlite.Model.Resolved
