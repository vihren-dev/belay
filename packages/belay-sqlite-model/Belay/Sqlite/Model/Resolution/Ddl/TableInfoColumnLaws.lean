module

import Belay.Sqlite.Model.Catalog.CatalogLaws
import Belay.Sqlite.Model.Catalog.ColumnReferenceLaws
import Belay.Sqlite.Model.Resolution.Select.OperandArmsLaws
import Belay.Sqlite.Model.Values.Core.IdentifierLaws
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Ddl.PragmaRows
import all Belay.Sqlite.Model.Resolution.Ddl.TableInfoSourceLaws
import all Belay.Sqlite.Model.Resolution.Scope.Scope
import all Belay.Sqlite.Model.Resolution.Scope.ScopeNames
import all Belay.Sqlite.Model.Resolution.Select.FunctionSources
import all Belay.Sqlite.Model.Resolution.Select.MergedNames
import all Init.Data.ByteArray.Basic
import all Init.Data.String.Defs
public import Belay.Sqlite.Model.Resolution.Ddl.TableInfoSourceLaws
public import Belay.Sqlite.Model.Resolution.Scope.ScopeNames
public import Belay.Sqlite.Model.Resolution.Select.OperandProjection

public section

set_option doc.verso true

/-! The declared-type column of pragma_table_info has position two and binary collation. -/

namespace Belay.Sqlite.Model

/-- For every table-info reference, argument and rows, the unqualified name
{lit}`type` resolves to the declared-type cell at position 2. Proof sketch: the
pragma's fixed visible column names put only {lit}`type` at that position. -/
theorem tableInfoScope_resolveName_type (reference : Syntax.TableReference) (argument : List UInt8)
    (rows : List (List Value)) :
    (tableInfoScope reference argument rows).resolveName (name! "type") = .found 2 [2] := by
  have position : columnPosition (tableInfoNames.map (fun name =>
      ({ name := Identifier.ofString name, declaredType := none } : CatalogColumn)) ++
      [{ name := Identifier.ofString "arg", declaredType := none },
       { name := Identifier.ofString "schema", declaredType := none }]) (name! "type") = some 2 := by
    simp only [tableInfoNames, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      columnPosition_cons, Identifier.sameName_ofString]
    decide +kernel
  simp [tableInfoScope, pragmaSource, Scope.place, Scope.resolveName, Scope.depths,
    Scope.resolveAt, Scope.resolveStep, position]

/-- For every table-info reference, argument, rows, quote kind, subquery shapes and
misuse flag, the name {lit}`type` resolves to column 2 with BLOB affinity, which
converts no value. Proof sketch: use {name}`tableInfoScope_resolveName_type` and
read the fixed column's affinity. -/
theorem resolveOperand_tableInfo_type (dqs : Bool) (reference : Syntax.TableReference)
    (argument : List UInt8) (rows : List (List Value)) (quote : Syntax.QuoteKind)
    (shapes : SubqueryShapes) (misuse : Bool) :
    resolveOperand dqs (tableInfoScope reference argument rows) shapes misuse
        (.identifier (name! "type") quote) = .ok (.column 2, some .blob) := by
  simp only [traced_arms, tableInfoScope_resolveName_type]
  simp [Scope.nameRead, Scope.nameOperand, Scope.affinityAt, tableInfoScope, pragmaSource, Scope.place,
    Scope.argumentCell, Scope.triggerCell, Scope.columns, tableInfoNames,
    CatalogColumn.affinity_undeclared]

/-- For every table-info reference, argument and rows, its declared-type cell uses
BINARY collation. Proof sketch: the fixed pragma columns declare no collation. -/
theorem tableInfoScope_collation_type (reference : Syntax.TableReference) (argument : List UInt8)
    (rows : List (List Value)) :
    (tableInfoScope reference argument rows).columns[2]?.map (·.collation) = some Collation.binary := by
  simp [tableInfoScope, pragmaSource, Scope.place, tableInfoNames, Scope.columns]

end Belay.Sqlite.Model
