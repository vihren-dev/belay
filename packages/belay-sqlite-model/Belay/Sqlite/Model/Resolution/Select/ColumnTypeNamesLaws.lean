module

public import Belay.Sqlite.Model.Resolution.Select.ColumnTypeNames
import all Belay.Sqlite.Model.Resolution.Scope.Scope
import all Belay.Sqlite.Model.Resolution.Select.ColumnTypeNames
import all Belay.Sqlite.Model.Resolution.Select.SubqueryShapes

public section

set_option doc.verso true

/-! A physical table has ordinary affinity metadata. -/

namespace Belay.Sqlite.Model

/-- In the scope of one physical table read from the catalog, every name resolution has ordinary
affinity metadata. Proof sketch: split on the name resolution and simplify the metadata of the single-table scope. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem Scope.nameFlexibleNumeric_singleAt (position : Option Nat) (name : Identifier)
    (columns : List CatalogColumn) (hasRowid aliased : Bool) (resolution : NameResolution) :
    (Scope.singleAt position name columns hasRowid aliased).nameFlexibleNumeric resolution = false := by
  unfold Scope.nameFlexibleNumeric
  split <;> simp [Scope.flexibleNumericAt, Scope.singleAt]

/-- Every expression in a physical table scope read from the catalog, with no resolved subqueries,
has ordinary affinity metadata. Proof sketch: follow the recursion on the expression and apply {name}`Scope.nameFlexibleNumeric_singleAt` to column names. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem Syntax.Expr.flexibleNumeric_singleAt (position : Option Nat) (name : Identifier)
    (columns : List CatalogColumn) (hasRowid aliased : Bool) (current : Option Nat) (value : Syntax.Expr) :
    value.flexibleNumeric (Scope.singleAt position name columns hasRowid aliased) { current } = false := by
  fun_induction Syntax.Expr.flexibleNumeric (Scope.singleAt position name columns hasRowid aliased) { current } value <;>
    simp_all [Scope.nameFlexibleNumeric_singleAt,
      SubqueryShapes.find, SubqueryShapes.base]

end Belay.Sqlite.Model
