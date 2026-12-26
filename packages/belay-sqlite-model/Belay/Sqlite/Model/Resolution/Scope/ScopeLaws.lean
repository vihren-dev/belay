module

public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Select.JoinUsing
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws

public section

set_option doc.verso true

/-! The positions that name resolution reads (ADR 0022, D3, slice 4). Over a scope whose sources
all end below a width, an unqualified or qualified name reads only positions below the width.
{lit}`OperandBoundsLaws` uses this to show that the CHECK constraints and the index terms that
resolution makes read only the columns of their table. -/

namespace Belay.Sqlite.Model

/-- For the given scope and width: every source of the scope ends at or below the width, that is
its offset plus its number of columns is at most the width. The scope of one table
({name}`Scope.single`) has this property for the width of the table. An empty scope has it for
every width. -/
def Scope.Bounded (scope : Scope) (width : Nat) : Prop :=
  ∀ source ∈ scope, source.offset + source.columns.length ≤ width

/-- For the given width and name resolution: a name that is found reads only positions below the
width. A missing or ambiguous name requires nothing. -/
def NameResolution.Below (width : Nat) : NameResolution → Prop
  | .found _ reads => ∀ position ∈ reads, position < width
  | .missing | .ambiguous => True

/-- For every {Lean.Doc.name}`ScopeSource`, identifier and index, if {Lean.Doc.name}`ScopeSource.lookupIndex`
returns that index for the identifier, it is strictly below the length of the source's columns.
Proof sketch: a declared slot comes from the column list, and a rowid
slot passes the explicit width check. -/
theorem ScopeSource.lookupIndex_lt {source : ScopeSource} {name : Identifier} {index : Nat}
    (found : source.lookupIndex name = some index) : index < source.columns.length := by
  unfold ScopeSource.lookupIndex at found
  split at found
  · exact columnPosition_lt found
  · rename_i slot _
    cases h : columnPosition source.columns name with
    | some i =>
      rw [h] at found
      exact columnPosition_lt (h.trans found)
    | none =>
      rw [h] at found
      change (if rowidName name && slot < source.columns.length then some slot else none) = some index at found
      split at found
      · rename_i check
        cases found
        simp only [Bool.and_eq_true, decide_eq_true_eq] at check
        exact check.2
      · contradiction

/-- For every width, name, resolution so far and source that ends below the width: if the
resolution so far reads below the width, so does the resolution after the source
({name}`Scope.resolveStep`). Proof sketch: a column of the source is at its offset plus a
position below its number of columns, and every other case keeps or appends to the positions. -/
theorem Scope.resolveStep_below {width : Nat} (name : Identifier) {result : NameResolution} {source : ScopeSource}
    (ends : source.offset + source.columns.length ≤ width) (below : result.Below width) :
    (Scope.resolveStep name result source).Below width := by
  unfold Scope.resolveStep
  split
  · exact below
  · rename_i index found
    have := ScopeSource.lookupIndex_lt found
    simp only [NameResolution.Below, List.mem_singleton, forall_eq]
    omega
  · trivial
  · rename_i index first reads found
    have := ScopeSource.lookupIndex_lt found
    split
    · split
      · exact below
      · simp only [NameResolution.Below, List.mem_singleton, forall_eq]
        omega
      · simp only [NameResolution.Below, List.mem_append, List.mem_singleton] at below ⊢
        rintro position (member | equal)
        · exact below position member
        · omega
    · trivial

/-- For every scope that ends below a width, name and depth, the resolution of the name at the
depth reads below the width ({name}`Scope.resolveAt`). Proof sketch: induction over the sources of
the fold, with {name}`Scope.resolveStep_below` for each source that is used. -/
theorem Scope.resolveAt_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) (name : Identifier)
    (depth : Nat) : (scope.resolveAt name depth).Below width := by
  have step : ∀ (sources : Scope) (state : NameResolution), state.Below width → (∀ source ∈ sources,
      source.offset + source.columns.length ≤ width) →
      (sources.foldl (fun result source =>
        if source.namesVisible && source.depth == depth && !source.trigger then Scope.resolveStep name result source else result) state).Below width := by
    intro sources
    induction sources with
    | nil => intro state holds _; exact holds
    | cons source rest ih =>
      intro state holds ends
      apply ih _ _ fun other member => ends other (List.mem_cons_of_mem _ member)
      dsimp only
      split
      · exact Scope.resolveStep_below name (ends source List.mem_cons_self) holds
      · exact holds
  exact step scope .missing trivial bounded

/-- For every scope that ends below a width and every name, the resolution of the name reads below
the width ({name}`Scope.resolveName`). Proof sketch: the result is the resolution of one depth
({name}`Scope.resolveAt_below`), or missing. -/
theorem Scope.resolveName_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) (name : Identifier) :
    (scope.resolveName name).Below width := by
  unfold Scope.resolveName
  cases found : ((List.range scope.depths).map (scope.resolveAt name)).find? (· != .missing) with
  | none => trivial
  | some result =>
    have member := List.mem_of_find?_eq_some found
    simp only [List.mem_map] at member
    obtain ⟨depth, _, same⟩ := member
    simpa [← same] using Scope.resolveAt_below bounded name depth

/-- For every scope that ends below a width, the scope without some sources ends below it. Proof
sketch: a source of the filtered scope is a source of the original scope. -/
theorem Scope.bounded_filter {width : Nat} {scope : Scope} (bounded : scope.Bounded width) (keep : ScopeSource → Bool) :
    Scope.Bounded (scope.filter keep) width :=
  fun source member => bounded source (List.mem_filter.mp member).1

/-- For every scope that ends below a width, source name and column name, the resolution of the
qualified name reads below the width ({name}`Scope.resolveQualified`). Proof sketch: each branch
resolves a name over a sub-scope ({name}`Scope.bounded_filter`) or over the trigger rows with
changed depth, which keep their offsets and columns, with {name}`Scope.resolveName_below`. -/
theorem Scope.resolveQualified_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width)
    (source column : Identifier) : (scope.resolveQualified source column).Below width := by
  have named := Scope.bounded_filter bounded (·.named source)
  have real := Scope.bounded_filter named (!·.trigger)
  unfold Scope.resolveQualified
  dsimp only
  have atBelow := Scope.resolveAt_below real column 0
  have deeper := Scope.resolveName_below (Scope.bounded_filter real fun source => source.depth != 0) column
  cases hrows : List.filter (·.trigger) (List.filter (·.named source) scope) with
  | nil => exact Scope.resolveName_below real column
  | cons first rest =>
    have rowsBound : Scope.Bounded ((first :: rest).map fun row => ({ row with depth := 0, trigger := false } : ScopeSource)) width := by
      intro found member
      obtain ⟨row, inRows, same⟩ := List.mem_map.mp member
      subst same
      rw [← hrows] at inRows
      exact named row (List.mem_filter.mp inRows).1
    have rowsName := Scope.resolveName_below rowsBound column
    cases hat : Scope.resolveAt (List.filter (!·.trigger) (List.filter (·.named source) scope)) column 0 with
    | missing =>
      dsimp only
      cases inner : Scope.resolveName ((first :: rest).map fun row => { row with depth := 0, trigger := false }) column with
      | missing => exact deeper
      | ambiguous => trivial
      | found first reads => rw [inner] at rowsName; exact rowsName
    | ambiguous => trivial
    | found first reads => rw [hat] at atBelow; exact atBelow

/-- For every scope that ends below a width, source name, column name and optional schema, if the
resolution of the qualified name ({name}`Scope.resolveSchemaQualified`) finds a column, then the positions that it
reads are below the width. A name that is missing or ambiguous reads no position, so the statement requires
nothing of it.
Proof sketch: the schema qualifier only filters the scope ({name}`Scope.bounded_filter`), and
{name}`Scope.resolveQualified_below` applies to the filtered scope. -/
theorem Scope.resolveSchemaQualified_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width)
    (source column : Identifier) (schema : Option Identifier) :
    (scope.resolveSchemaQualified source column schema).Below width := by
  unfold Scope.resolveSchemaQualified Scope.inSchema
  cases schema with
  | none => exact Scope.resolveQualified_below bounded source column
  | some schema => exact Scope.resolveQualified_below (Scope.bounded_filter bounded _) source column

/-! A single table fits the width of its columns. -/

/-- For every name, columns and rowid flag, the scope of one table ends below the number of its columns ({name}`Scope.Bounded`). Proof sketch: the only source has offset zero.  -/
theorem Scope.single_bounded (name : Identifier) (columns : List CatalogColumn) (hasRowid : Bool) :
    (Scope.single name columns hasRowid).Bounded columns.length := by
  intro source member
  simp only [Scope.single, List.mem_singleton] at member
  subst member
  simp

/-! The resolution of the name of a column in the scope of one source (ADR 0017, S4): the columns of
the scope of a table, and the laws that a name which the table has resolves to its column at its
position, with the affinity of the column. A law covers the names that the table has and says
nothing about the others, which can be a double-quoted text. -/

variable {dqs : Bool} {scope : Scope} {shapes : SubqueryShapes} {misuse : Bool}

/-- The columns of the scope of one source are the columns of the source. Proof sketch: the
definitions compute. -/
theorem Scope.columns_single (source : Identifier) (columns : List CatalogColumn) (hasRowid : Bool) :
    (Scope.single source columns hasRowid).columns = columns := by
  simp [Scope.columns, Scope.single]

/-- The columns of the scope of one source read from the catalog are the columns of the source. Proof
sketch: the definitions compute. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem Scope.columns_singleAt (position : Option Nat) (source : Identifier) (columns : List CatalogColumn)
    (hasRowid aliased : Bool) : (Scope.singleAt position source columns hasRowid aliased).columns = columns := by
  simp [Scope.columns, Scope.singleAt]

/-- In the scope of one source read from the catalog, an unqualified name that names the column at
position {lit}`index` resolves to that column alone. Proof sketch: as {lit}`resolveName_one_source`. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem resolveName_one_source_at {position : Option Nat} {name : Identifier} {source : Identifier}
    {columns : List CatalogColumn} {hasRowid aliased : Bool} {index : Nat} (found : columnPosition columns name = some index) :
    (Scope.singleAt position source columns hasRowid aliased).resolveName name = .found index [index] := by
  simp [Scope.resolveName, Scope.depths, Scope.singleAt, Scope.resolveAt, Scope.resolveStep, found]

/-- In the scope of one source, an unqualified name that names the column at position {lit}`index`
resolves to that column alone. Proof sketch: the scope has one source at depth 0 that is no
trigger's row, so the name resolves to the first column of the name in it
({name}`Scope.resolveStep`). -/
theorem resolveName_one_source {name : Identifier} {source : Identifier} {columns : List CatalogColumn}
    {hasRowid : Bool} {index : Nat} (found : columnPosition columns name = some index) :
    (Scope.single source columns hasRowid).resolveName name = .found index [index] := by
  simp [Scope.resolveName, Scope.depths, Scope.single, Scope.resolveAt, Scope.resolveStep, found]

/-- In the scope of one source, an unqualified name that names the column at position {lit}`index`
resolves to that column, with the affinity of the column. The law covers a name that the scope finds and says nothing about a name that it does not find. Proof sketch: the name resolves to the
column alone ({name}`resolveName_one_source`), and no cell of the source is an argument cell or a
trigger cell. -/
theorem resolveOperand_identifier_single {name : Identifier} {quote : Syntax.QuoteKind} {source : Identifier}
    {columns : List CatalogColumn} {hasRowid : Bool} {index : Nat} (found : columnPosition columns name = some index) :
    resolveOperand dqs (Scope.single source columns hasRowid) shapes misuse (.identifier name quote) =
      .ok (.column index, columns[index]?.map CatalogColumn.affinity) := by
  simp only [traced_arms, resolveName_one_source found]
  simp [Scope.nameRead, Scope.nameOperand, Scope.affinityAt, Scope.single, Scope.argumentCell, Scope.triggerCell, Scope.columns]

/-- In the scope of one source read from the catalog, an unqualified name that names the column at
position {lit}`index` resolves to that column, with the affinity of the column. The law covers a name that the
scope finds and says nothing about a name that it does not find. Proof sketch: as
{name}`resolveOperand_identifier_single`, with {name}`resolveName_one_source_at`. The result is the same whether the source has an alias or not ({lit}`aliased`), because the flag only tells a name trace whether the table was written with an alias. -/
theorem resolveOperand_identifier_singleAt {position : Option Nat} {name : Identifier} {quote : Syntax.QuoteKind}
    {source : Identifier} {columns : List CatalogColumn} {hasRowid aliased : Bool} {index : Nat}
    (found : columnPosition columns name = some index) :
    resolveOperand dqs (Scope.singleAt position source columns hasRowid aliased) shapes misuse (.identifier name quote) =
      .ok (.column index, columns[index]?.map CatalogColumn.affinity) := by
  simp only [traced_arms, resolveName_one_source_at found]
  simp [Scope.nameRead, Scope.nameOperand, Scope.affinityAt, Scope.singleAt, Scope.argumentCell, Scope.triggerCell,
    Scope.columns]

/-- A name of a column of the table at a catalog position resolves to the column at its position,
with its affinity. The law covers a name that the table has and says nothing about a name that it does not have. Proof sketch: {name}`tableScope` is the scope of one source, so this is
{name}`resolveOperand_identifier_singleAt`. -/
theorem resolveOperand_identifier_table {catalog : Catalog} {reference : Syntax.TableReference}
    {position : Nat} {table : CatalogTable} {name : Identifier} {quote : Syntax.QuoteKind} {index : Nat}
    (found : columnPosition table.columns name = some index) :
    resolveOperand dqs (tableScope catalog reference position table) shapes misuse (.identifier name quote) =
      .ok (.column index, table.columns[index]?.map CatalogColumn.affinity) :=
  resolveOperand_identifier_singleAt found

/-! With no aliases in scope an expression cannot refer to an alias. -/

mutual
/-- For every scope and expression, the expression names no alias of an empty list of aliases.
Proof sketch: structural recursion; an identifier needs an alias, and every other form asks its
parts. -/
theorem namesAlias_nil (scope : Scope) : (expression : Syntax.Expr) → namesAlias scope [] expression = false
  | .identifier .. => by simp [namesAlias]
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right
  | .concatenate left right => by simp [namesAlias, namesAlias_nil scope left, namesAlias_nil scope right]
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ | .inQuery operand .. => by simp [namesAlias, namesAlias_nil scope operand]
  | .call _ arguments | .caseOf arguments _ => by simp [namesAlias, namesAliasIn_nil scope arguments]
  | .inList operand values _ => by simp [namesAlias, namesAlias_nil scope operand, namesAliasIn_nil scope values]
  | .between operand low high _ => by
    simp [namesAlias, namesAlias_nil scope operand, namesAlias_nil scope low, namesAlias_nil scope high]
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .callStar _ | .qualified ..
  | .exists _ | .subquery _ | .raise .. => by simp [namesAlias]

/-- For every scope and list of expressions, no expression names an alias of an empty list of
aliases ({name}`namesAlias_nil`). Proof sketch: recursion on the list; the head is
{name}`namesAlias_nil` and the tail is the recursive call. -/
theorem namesAliasIn_nil (scope : Scope) : (expressions : List Syntax.Expr) → namesAliasIn scope [] expressions = false
  | [] => by simp [namesAliasIn]
  | argument :: rest => by simp [namesAliasIn, namesAlias_nil scope argument, namesAliasIn_nil scope rest]
end

end Belay.Sqlite.Model
