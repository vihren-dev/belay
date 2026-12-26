module

public import Belay.Sqlite.Model.Resolution.Ddl.PragmaRows
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.QueryBody
public import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.OperandLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Values.Core.ValueLaws
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Ddl.PragmaRows
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.JoinUsing
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.Sources
import all Init.Data.ByteArray.Basic
import all Init.Data.String.Defs

public section

set_option doc.verso true

/-! Resolve a table-valued pragma into a single source. -/

namespace Belay.Sqlite.Model

/-- The scope of the source {lit}`pragma_table_info('t')` with the rows of the table: the eight cells of
{name}`pragmaSource`, the six columns of the pragma and the two hidden cells, under the alias of the reference or
else the name of the function. -/
def tableInfoScope (reference : Syntax.TableReference) (argument : List UInt8) (rows : List (List Value)) : Scope :=
  Scope.place [(pragmaSource reference argument tableInfoNames rows).2] 0

/-- For every catalog, reference to the function {lit}`pragma_table_info` with one text argument, when the catalog has no
table or view with the name of the function and has rows for the table of the argument, a {lit}`FROM` clause of that reference alone
resolves to the one inner pragma source with those rows, and the scope of {name}`tableInfoScope`. The source reference has no indexed query.
The result holds for every derived-source callback and diagnostic prefix; neither is read on this
successful pragma path. Leave both at their defaults for a query without derived sources.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: unfold
{name}`resolveSources` and {name}`pragmaReference`; the reference has arguments and the prefix {lit}`pragma_`, so
{name}`resolveReference` takes the pragma branch, and the scope of one source is placed at offset 0. -/
theorem resolveSources_tableInfo (catalog : Catalog) (reference : Syntax.TableReference) (argument : List UInt8)
    (rows : List (List Value)) (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = some [.string argument])
    (isFunction : reference.table.isKeyword (bytes! "pragma_table_info") = true)
    (notTable : catalog.findTable reference.table = none)
    (notView : catalog.findView reference.table = none)
    (info : catalog.tableInfoRows ⟨argument⟩ = some rows)
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) :
    resolveSources catalog (some reference) [] 0 queries prefix_ = .ok ([{
        item := .pragma (pragmaSource reference argument tableInfoNames rows).1, kind := .inner, condition := .none }],
      tableInfoScope reference argument rows) := by
  have prefixed := Identifier.pragma_prefix_of_isKeyword _ isFunction
  have owner : ({} : ReadEnvironment).lookup catalog reference = some (.main, catalog) := by
    simp [ReadEnvironment.lookup, current, guard, pure, bind, Option.bind]
  simp [resolveSources_some, resolveReference, resolveReferenceTraced, owner, namedSource, current, arguments, prefixed, pragmaReference, notTable, notView, isFunction, info,
    maximumJoinTables, mergeJoinsTraced, mergeJoins, resolveAll, resolveAllFrom, Bind.bind, Except.bind, Except.mapError,
    joinOperator, tableInfoScope, Scope.place, traced_drop]

/-- The first source of a query that is a pragma with the rows of the pragma, as an inner join without a condition. -/
def Resolved.QuerySource.pragma (rows : Resolved.PragmaRows) : Resolved.QuerySource :=
  { kind := .inner, source := .pragma rows, condition := none }

/-- For every pragma result, the plain pragma source has no expressions.
Proof sketch: neither the source nor the join supplies an expression. -/
theorem Resolved.QuerySource.pragma_expressions (rows : Resolved.PragmaRows) :
    (Resolved.QuerySource.pragma rows).expressions = [] := by rfl

/-- The one inner pragma source without a condition, which {name}`resolveSources_tableInfo` gives, resolves to the
source {name}`Resolved.QuerySource.pragma`, for any scope and quote setting. Proof sketch: unfold the resolver and the
join condition check; there is no condition to resolve. -/
theorem resolvePendingSources_pragma (dqs : Bool) (scope : Scope) (rows : Resolved.PragmaRows) :
    resolvePendingSources dqs scope [{ item := .pragma rows, kind := .inner, condition := .none }] =
      .ok [Resolved.QuerySource.pragma rows] := by
  simp [resolvePendingSources_arm, resolveJoinCondition_none, resolveAll, resolveAllFrom, Bind.bind, Except.bind, Pure.pure,
    Except.pure, Resolved.QuerySource.pragma]

/-! The declared-type column of pragma_table_info has position two and binary collation. -/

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

/-- The byte-array conversion used by {name}`pragmaText` preserves every byte.
Proof sketch: the loop's reversed accumulator followed by the unread suffix is invariant. -/
private theorem byteArray_toList_data (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  suffices loop : ∀ index acc, ByteArray.toList.loop bytes index acc =
      acc.reverse ++ bytes.data.toList.drop index by
    simpa [ByteArray.toList] using loop 0 []
  intro index acc
  fun_induction ByteArray.toList.loop bytes index acc with
  | case1 index acc within ih =>
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    conv => rhs; rw [List.drop_eq_getElem_cons (by simpa [ByteArray.size_data] using within)]
    congr 1
    simp [ByteArray.get!, within, ByteArray.size_data]
  | case2 index acc past =>
    rw [List.drop_eq_nil_of_le (by simpa [ByteArray.size_data] using Nat.le_of_not_gt past), List.append_nil]

/-- For every two strings, equal pragma text values imply equal strings. Proof sketch:
{name}`pragmaText` preserves UTF-8 bytes, and Lean's UTF-8 representation is injective. -/
theorem pragmaText_injective (first second : String) (same : pragmaText first = pragmaText second) :
    first = second := by
  simp only [pragmaText, Value.text.injEq, byteArray_toList_data, Array.toList_inj,
    String.toUTF8_eq_toByteArray] at same
  apply String.toByteArray_inj.mp
  exact ByteArray.ext same
/-- For every column whose pragma type cell is exactly {lit}`INTEGER`, its comparison
affinity is INTEGER or BLOB. The BLOB case permits an arbitrary catalog column marked
STRICT ANY; no coherence assumption between those metadata fields is required. Proof
sketch: recover the declared type with {Lean.Doc.name}`pragmaText_injective`, then inspect the
STRICT ANY override in {Lean.Doc.name}`CatalogColumn.affinity`. -/
theorem CatalogColumn.affinity_of_integer_pragma (column : CatalogColumn)
    (reported : pragmaText (column.declaredType.getD "") = pragmaText "INTEGER") :
    column.affinity = .integer ∨ column.affinity = .blob := by
  have text := pragmaText_injective _ _ reported
  have declared : column.declaredType = some "INTEGER" := by
    cases found : column.declaredType with
    | none => simp [found] at text
    | some value =>
      have valueEq : value = "INTEGER" := by simpa [found] using text
      simp [valueEq]
  rw [CatalogColumn.affinity_eq, declared]
  split
  · exact .inr rfl
  · exact .inl (affinityOf_of_aliasesRowid aliasesRowid_integer)

/-! The name column of pragma_table_info has position one and binary collation. -/

/-- For every catalog and name for which the catalog finds a table, the rows of {lit}`pragma_table_info` for the name are
the rows of the table that the pragma gives ({name}`CatalogTable.infoRows`). Proof sketch: the definition of
{name}`Catalog.tableInfoRows` for a name that the catalog finds. -/
theorem Catalog.tableInfoRows_of_findTable (catalog : Catalog) (name : Identifier) (position : Nat) (table : CatalogTable)
    (found : catalog.findTable name = some (position, table)) : catalog.tableInfoRows name = some table.infoRows := by
  simp [Catalog.tableInfoRows, found]

/-- For every reference, argument and rows, the unqualified name {lit}`name` resolves in the scope of
{lit}`pragma_table_info` ({name}`tableInfoScope`) to the cell 1 of the pragma, read alone. Proof sketch: the scope has
one source with the eight cells of {name}`pragmaSource`, and only cell 1 has the name; the computation does not read the
name of the source. -/
theorem tableInfoScope_resolveName_name (reference : Syntax.TableReference) (argument : List UInt8)
    (rows : List (List Value)) :
    (tableInfoScope reference argument rows).resolveName (name! "name") = .found 1 [1] := by
  have position : columnPosition (tableInfoNames.map (fun name =>
      ({ name := Identifier.ofString name, declaredType := none } : CatalogColumn)) ++
      [{ name := Identifier.ofString "arg", declaredType := none }, { name := Identifier.ofString "schema", declaredType := none }])
      (name! "name") = some 1 := by
    simp only [tableInfoNames, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      columnPosition_cons, Identifier.sameName_ofString]
    decide +kernel
  simp [tableInfoScope, pragmaSource, Scope.place, Scope.resolveName, Scope.depths, Scope.resolveAt, Scope.resolveStep,
    position]

/-- For every reference, argument, rows, quote kind, shapes and misuse flag, the name {lit}`name` resolves in the scope of
{lit}`pragma_table_info` ({name}`tableInfoScope`) to cell 1 of the pragma, with the affinity {lit}`BLOB` of a column without
a declared type, which converts nothing. Proof sketch: the name resolves to cell 1 alone ({name}`tableInfoScope_resolveName_name`), and the cell is neither an
argument cell nor a trigger cell. -/
theorem resolveOperand_tableInfo_name (dqs : Bool) (reference : Syntax.TableReference) (argument : List UInt8)
    (rows : List (List Value)) (quote : Syntax.QuoteKind) (shapes : SubqueryShapes) (misuse : Bool) :
    resolveOperand dqs (tableInfoScope reference argument rows) shapes misuse (.identifier (name! "name") quote) =
      .ok (.column 1, some .blob) := by
  simp only [traced_arms, tableInfoScope_resolveName_name]
  simp [Scope.nameRead, Scope.nameOperand, Scope.affinityAt, tableInfoScope, pragmaSource, Scope.place, Scope.argumentCell,
    Scope.triggerCell, Scope.columns, tableInfoNames, CatalogColumn.affinity_undeclared]

/-- For every reference, argument and rows, the collation of cell 1 of the pragma {lit}`pragma_table_info`, which holds the
name, is {lit}`BINARY` ({name}`tableInfoScope`): the cells of the pragma have no declared collation, so the comparison of the
name with a text compares bytes. Proof sketch: the scope has the eight cells of {name}`pragmaSource`, which have the
default collation. -/
theorem tableInfoScope_collation_name (reference : Syntax.TableReference) (argument : List UInt8)
    (rows : List (List Value)) :
    (tableInfoScope reference argument rows).columns[1]?.map (·.collation) = some Collation.binary := by
  simp [tableInfoScope, pragmaSource, Scope.place, tableInfoNames, Scope.columns]

/-- Every pair of the indexed list has a first part that is an item of the list. Proof sketch: the first parts of the
indexed list are the list ({name}`List.zipIdx_map_fst`). -/
theorem List.mem_of_mem_zipIdx_fst {α : Type} {list : List α} {start : Nat} {pair : α × Nat} (member : pair ∈ list.zipIdx start) :
    pair.1 ∈ list := by
  have := List.mem_map_of_mem (f := Prod.fst) member
  rwa [List.zipIdx_map_fst] at this

/-- Every item of a list is the first part of some pair of the indexed list. Proof sketch: the first parts of the indexed
list are the list ({name}`List.zipIdx_map_fst`). -/
theorem List.exists_mem_zipIdx_of_mem {α : Type} {list : List α} {start : Nat} {item : α} (member : item ∈ list) :
    ∃ index, (item, index) ∈ list.zipIdx start := by
  have : item ∈ (list.zipIdx start).map Prod.fst := by rwa [List.zipIdx_map_fst]
  obtain ⟨⟨found, index⟩, inside, rfl⟩ := List.mem_map.mp this
  exact ⟨index, inside⟩

/-- For every table, argument and predicate of four values, some row of {lit}`pragma_table_info` passes the predicate
on its name, declared type, NOT NULL flag and primary-key position exactly when a column of the table that is not
generated passes it on those metadata values. The column position is its index in the full column list. The declared
type is empty text when absent; the flag is 1 when the column is marked NOT NULL and 0 otherwise. The primary-key
position is the first position of the column in the key, counted from 1, or 0 outside the key.
For example, a predicate can require a column named {lit}`cents` with declared type {lit}`INTEGER`. Use
{lean}`fun (_ _ _ _ : Value) => True` to ask only whether a row exists. The argument and NULL are the two hidden cells of each row.
Proof sketch: remove the two maps of {name}`CatalogTable.infoRows`, retain the full column position through the filter,
and read the four cells of {name}`tableInfoRow`. The extra index after the filter changes only the unused CID cell. -/
theorem CatalogTable.exists_pragmaRow_metadata (table : CatalogTable) (argument : List UInt8)
    (test : Value → Value → Value → Value → Prop) :
    (∃ row ∈ table.infoRows.map (· ++ [Value.text argument, Value.null]),
      test (row[1]?.getD .null) (row[2]?.getD .null) (row[3]?.getD .null) (row[5]?.getD .null)) ↔
      ∃ entry ∈ table.columns.zipIdx, entry.1.generated.isNone = true ∧
        test (.text entry.1.name.bytes) (pragmaText (entry.1.declaredType.getD ""))
          (.integer (if entry.1.notNull then 1 else 0))
          (.integer (Int.ofNat ((table.primaryKey.idxOf? entry.2).map (· + 1) |>.getD 0))) := by
  unfold CatalogTable.infoRows
  simp only [List.mem_map]
  constructor
  · rintro ⟨row, ⟨info, ⟨⟨⟨column, position⟩, cid⟩, member, rfl⟩, rfl⟩, passes⟩
    have stored := List.mem_of_mem_zipIdx_fst member
    simp only at stored
    obtain ⟨inColumns, generated⟩ := List.mem_filter.mp stored
    exact ⟨(column, position), inColumns, by simpa using generated, by simpa [tableInfoRow] using passes⟩
  · rintro ⟨⟨column, position⟩, indexed, generated, passes⟩
    obtain ⟨cid, stored⟩ := List.exists_mem_zipIdx_of_mem (start := 0)
      (List.mem_filter (p := fun pair : CatalogColumn × Nat => pair.fst.generated.isNone).mpr ⟨indexed, generated⟩)
    exact ⟨_, ⟨_, ⟨_, stored, rfl⟩, rfl⟩, by simpa [tableInfoRow] using passes⟩

/-- For every table, argument and test {lit}`Q` of a value, some row of the pragma {lit}`pragma_table_info` for the table
(a row of {name}`CatalogTable.infoRows` with the argument and NULL as its two hidden cells) passes the test with its name
column (cell 1) exactly when the table has a column that is not generated whose name, as text, passes the test. The test
sees the bytes of the name, so a test of equality with a text is a comparison of bytes and the case of the letters
matters. Proof sketch: specialize {name}`CatalogTable.exists_pragmaRow_metadata` to the name cell and remove the unused
column index with {name}`List.zipIdx_map_fst`. -/
theorem CatalogTable.exists_pragmaRow_name (table : CatalogTable) (argument : List UInt8) (test : Value → Prop) :
    (∃ row ∈ table.infoRows.map (· ++ [Value.text argument, Value.null]), test (row[1]?.getD Value.null)) ↔
      ∃ column ∈ table.columns, column.generated.isNone = true ∧ test (.text column.name.bytes) := by
  rw [table.exists_pragmaRow_metadata argument (fun name _ _ _ => test name)]
  constructor
  · rintro ⟨⟨column, position⟩, indexed, generated, named⟩
    exact ⟨column, List.mem_of_mem_zipIdx_fst indexed, generated, named⟩
  · rintro ⟨column, inColumns, generated, named⟩
    obtain ⟨position, indexed⟩ := List.exists_mem_zipIdx_of_mem (start := 0) inColumns
    exact ⟨(column, position), indexed, generated, named⟩

end Belay.Sqlite.Model
