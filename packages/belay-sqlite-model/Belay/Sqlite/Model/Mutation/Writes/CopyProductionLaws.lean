module

public import Belay.Sqlite.Model.Mutation.Writes.InsertSelectSource
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Forms.ExprAnyLaws
import Belay.Sqlite.Model.Mutation.Writes.PlainScanProductionLaws
import Belay.Sqlite.Model.Query.Eval.CopyScanOrdersLaws
import Belay.Sqlite.Model.Query.Eval.InsertSelectSource
import Belay.Sqlite.Model.Query.Eval.SourceScanOrders
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws

public section

set_option doc.verso true

/-! A query that copies every source column yields the source cells, in each
order in which the database can scan the source table. -/

namespace Belay.Sqlite.Model

/-- A plain resolved SELECT of all columns of one table in their original order.
The caller supplies SQLite's result column names. -/
def Resolved.Query.copyOf (position width : Nat) (names : List String) : Resolved.Query :=
  .simple [.first position] none ((List.range width).map fun i => .scalar (.column i)) names

/-- For every source table satisfying {name}`Table.Admitted` at the given position in the
database, every list of result names, context with faultless and certain subquery runs and
either value of the streaming flag, take the query {name}`Resolved.Query.copyOf` at that
position with width equal to the number of columns of the source table. It selects every
source column in order. Each order in {name}`Table.accessOrders` gives one production
whose rows are that scan’s cell values and whose failure field is {lean}`(none : Option SourceFailure)`.
The result is exactly this list in scan order with only the first occurrence of each production. Proof sketch:
a simple projection contains no fallible calls. Each scan permutes the rows,
so its cells have the source width and projecting all its columns is identity. -/
theorem Resolved.Query.productions_copyOf (context : Resolved.EvalContext) (database : Database) (position : Nat)
    (table : Table) (names : List String) (streaming : Bool) (quiet : context.Quiet)
    (certain : context.Certain)
    (present : database.table position = some table) (admitted : table.Admitted) :
    (copyOf position table.shape.columns.length names).productions context database streaming =
      some (((Table.accessOrders database.catalog position table).map fun order =>
        ({ rows := order.map Row.values, failure := none } : SourceProduction)).eraseDups) := by
  let query := copyOf position table.shape.columns.length names
  have plain : query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true := by
    have mapped := List.map_map (l := List.range table.shape.columns.length)
      (f := Resolved.Expr.column) (g := Resolved.Output.scalar)
    unfold query copyOf
    simp only [Function.comp_def] at mapped
    rw [← mapped]
    rw [Resolved.Query.simple_scalar_expressions]
    simp [Resolved.QuerySource.first_expressions, List.all_eq_true]
    intro i _
    rw [Resolved.Expr.any_step]
    simp [Resolved.Expr.isFallibleCall_step]
  have shape := Resolved.Query.simple_eq [.first position] none
    ((List.range table.shape.columns.length).map fun i => .scalar (.column i)) names
  unfold query at plain
  unfold copyOf at plain ⊢
  rw [shape] at plain ⊢
  rw [Resolved.Query.productions_scan context _ database position table streaming rfl rfl rfl rfl rfl rfl rfl rfl
    plain quiet certain present (by rw [Resolved.Query.hasOrCondition_of_filter_none _ rfl]; rfl)]
  congr 2
  apply List.map_congr_left
  intro order member
  have perm := Table.accessOrders_perm database.catalog position table
    ((Table.rowidsDistinct_iff_nodup table).mp admitted.rowidsDistinct) order member
  have wide : ∀ cells ∈ order.map Row.values, cells.length = table.shape.columns.length := by
    simpa using fun row m => admitted.rowsWide.length_eq (perm.mem_iff.mp m)
  rw [Resolved.Query.results_copy rfl rfl rfl rfl rfl rfl context _ rfl rfl _ wide]

/-- Copying a table reads each source column in order. Proof sketch: specialize
the scalar projection formula to the column positions of the copy. -/
theorem Resolved.Query.copyOf_expressions (position width : Nat) (names : List String) :
    (Resolved.Query.copyOf position width names).expressions = (List.range width).map Resolved.Expr.column := by
  have h := Resolved.Query.simple_scalar_expressions [.first position] none
    ((List.range width).map Resolved.Expr.column) names
  simpa [Resolved.Query.copyOf, List.map_map, Function.comp_def, Resolved.QuerySource.first_expressions] using h

end Belay.Sqlite.Model
