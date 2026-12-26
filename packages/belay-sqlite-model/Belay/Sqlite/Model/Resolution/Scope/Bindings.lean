module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The names in scope of an expression (ADR 0012, amendment 2, "Names"): the sources of
a query or the one table of a write, each with its name and columns. A joined row is
the concatenation of the cells of the sources in order, so a column has a position in
that row. -/

namespace Belay.Sqlite.Model

/-- How the join of a source that merges a column changes an unqualified name of that
column (ADR 0012, amendment 3): an inner or left join keeps the left result, a right join
takes its own column, and a full join adds its column to a coalesce. -/
inductive MergeRule where
  /-- An inner or left join: the name keeps naming the left result. -/
  | keepLeft
  /-- A right join: the name names this source's column, with its affinity. -/
  | takeRight
  /-- A full join: the name is the coalesce of the left result and this column. -/
  | coalesce
  deriving Repr, DecidableEq

/-- SQLite applies different three-part name rules in CHECK and RETURNING. -/
inductive ColumnQualifier where
  /-- Qualify a table or view by its owning database. -/
  | owner
  /-- CHECK uses the table and column parts alone. -/
  | ignoreSchema
  /-- RETURNING accepts a table name but no database qualifier. -/
  | noSchema
  deriving Repr, DecidableEq

/-- One named source: the name that qualifies its columns (the alias as written, else the
table name as declared, or {lit}`json_each` for that function), its columns, the position
of its first cell in the joined row, and the columns that a {lit}`USING` or {lit}`NATURAL`
join merged into a left column. -/
structure ScopeSource where
  /-- The name of the source. -/
  name : Identifier
  /-- The source columns, including their normalized declarations for a query
  source. Expression origins and affinities have separate fields. -/
  columns : List CatalogColumn
  /-- Expression affinities for a derived source, including no affinity; none uses each
  catalog column's declared type. For example, the column of {lit}`SELECT 1` has none. -/
  affinities : Option (List (Option Affinity)) := none
  /-- Original declarations followed through a query source. None reads the
  declarations in {lit}`columns`, as for physical tables. -/
  originTypes : Option (List (Option String)) := none
  /-- SQLite's FLEXNUM flags for query columns. Empty means ordinary affinities,
  as for physical tables; this distinction controls normalized type names. -/
  flexibleNumeric : List Bool := []
  /-- The indexed query that supplies this source; none for catalog tables and functions. -/
  queryIndex : Option Nat := none
  /-- Whether a qualifier can name the source; false for an anonymous derived table. -/
  qualified : Bool := true
  /-- Whether SQL names and stars can see this source. Keep true for ordinary
  sources. A stored view hides ordinary caller names while retaining their cells
  so trigger rows keep their offsets. -/
  namesVisible : Bool := true
  /-- The position in the joined row of the source's first cell: the number of cells of
  the sources before it ({lit}`Scope.place`). 0 for the first source and for the table of a
  write. -/
  offset : Nat := 0
  /-- The positions in {name}`ScopeSource.columns` of the merged columns: {lit}`*` and
  unqualified names do not see them, and qualified names and {lit}`x.*` do. Empty for a
  source without {lit}`USING` or {lit}`NATURAL`, and for the table of a write. -/
  merged : List Nat := []
  /-- How the source's join changes an unqualified name of a merged column; the rule of
  an inner join for a source that merges nothing. -/
  mergeRule : MergeRule := .keepLeft
  /-- The positions in {name}`ScopeSource.columns` of the hidden columns, which {lit}`*` and
  {lit}`x.*` do not show and names do see: the {lit}`json` and {lit}`root` columns of
  {lit}`json_each`, or a physical rowid appended by a table scan. -/
  hidden : List Nat := []
  /-- The positions in {name}`ScopeSource.columns` of the hidden columns whose conditions SQLite
  passes to a table-valued pragma as its arguments: {lit}`arg` and {lit}`schema`. A name of one
  is the restriction {lit}`table-function`. Empty for every other source. -/
  arguments : List Nat := []
  /-- Whether the source has a rowid that {lit}`rowid`, {lit}`_rowid_` and {lit}`oid` name: a
  table that is not {lit}`WITHOUT ROWID`, and {lit}`json_each`. -/
  hasRowid : Bool := true
  /-- How many queries out the source is (ADR 0018, D1): 0 for a source of the query whose
  expressions resolution resolves, 1 for a source of the query around a subquery, and so on. -/
  depth : Nat := 0
  /-- Whether the source is a table or view of the fixed initial database of a two-state query,
  named as {lit}`before.t` ({name}`Syntax.initialSchemaName`). Only a schema-qualified name
  ({lit}`Scope.inSchema`) tells such a source from a current one; false for every other source. -/
  initial : Bool := false
  /-- Whether the source is a trigger's {lit}`NEW` or {lit}`OLD` row (ADR 0018, D5), which only a
  qualified name sees ({lit}`Scope.resolveQualified`); false for every other source. -/
  trigger : Bool := false
  /-- What kind of object the source is; a name trace reports it. A source that is built
  from the catalog sets it where it reads the catalog. -/
  role : SourceKind := .baseTable
  /-- The catalog position of a table or view; none for any other source. -/
  catalogPosition : Option Nat := none
  /-- Whether the table was written with an alias, which hides the name of the table from a qualifier;
  false for every other source. A rename of a table keeps the qualifier of an aliased source. -/
  aliased : Bool := false
  /-- The owning slot of a table or view. Use MAIN for a single database. -/
  schema : SchemaId := .main
  /-- The name of the owning slot in this connection, for example {lit}`temp`. -/
  schemaName : Identifier := Schemas.mainName
  /-- Special handling of a database part in this expression context. -/
  qualifier : ColumnQualifier := .owner
  /-- The slot available for implicit rowid names in a direct table read.
  This is the INTEGER PRIMARY KEY slot or one extra cell hidden from stars.
  Other scopes keep the restriction on reading a physical rowid. -/
  rowidIndex : Option Nat := none
  deriving Repr, DecidableEq

/-- The slot and observation time of this source. For example, {lit}`before.t` reads initial MAIN. -/
def ScopeSource.origin (source : ScopeSource) : Origin :=
  if source.initial then .initial source.schema else .current source.schema

/-- The sources in scope, in {lit}`FROM` order, each at its offset in the joined row;
empty where no table is in scope, as in a {lit}`VALUES` row. In a subquery the sources of the
queries around it come first, as their cells come first in its row ({name}`ScopeSource.depth`). -/
abbrev Scope := List ScopeSource

/-- The sources in order, each at the offset after the cells of the sources before it, from
{lit}`start`: 0 for a statement's query, the number of outer cells for a subquery. -/
def Scope.place (sources : List ScopeSource) (start : Nat := 0) : Scope :=
  (sources.foldl (fun (offset, placed) source =>
    (offset + source.columns.length, placed ++ [{ source with offset }])) (start, [])).2

/-- The sources of the query whose expressions resolution resolves, at depth 0. -/
def Scope.inner (scope : Scope) : Scope := scope.filter (·.depth == 0)

/-- The scope of a subquery: the sources of the scope around it, one depth further out,
followed by its own sources, which {name}`Scope.place` put after the outer cells. -/
def Scope.enclose (outer inner : Scope) : Scope :=
  outer.map (fun source => { source with depth := source.depth + 1 }) ++ inner

/-- Retain outer-cell positions while hiding ordinary caller names from a stored
view. Trigger NEW/OLD names remain available at their original offsets. -/
def Scope.forStoredView (scope : Scope) : Scope :=
  scope.map fun source => { source with namesVisible := source.namesVisible && source.trigger }

/-- The scope of one table under its name, as a write or a query of one table has;
{lit}`hasRowid` is false for a {lit}`WITHOUT ROWID` table. -/
def Scope.single (name : Identifier) (columns : List CatalogColumn) (hasRowid : Bool := true) : Scope :=
  [{ name, columns, hasRowid }]

/-- The scope of one table that was read from the catalog at {lit}`position`, as
{name}`Scope.single` gives it; the position is a fact for a name trace and changes no resolution. -/
def Scope.singleAt (position : Option Nat) (name : Identifier) (columns : List CatalogColumn)
    (hasRowid : Bool := true) (aliased : Bool := false) : Scope :=
  [{ name, columns, hasRowid, catalogPosition := position, aliased }]

/-- Whether the position of the concatenated row is a cell of a trigger's row
({name}`ScopeSource.trigger`). -/
def Scope.triggerCell (scope : Scope) (position : Nat) : Bool :=
  scope.any fun source => source.trigger && source.offset ≤ position && position < source.offset + source.columns.length

/-- Whether the position of the concatenated row is a cell of an argument column of a
table-valued pragma ({name}`ScopeSource.arguments`). -/
def Scope.argumentCell (scope : Scope) (position : Nat) : Bool :=
  scope.any fun source => source.arguments.any (source.offset + · == position)

/-- The columns of all sources, in the order of the concatenated row. -/
def Scope.columns (scope : Scope) : List CatalogColumn := scope.flatMap (·.columns)

/-- The affinity of a source column: its expression affinity for a derived source, otherwise
its declared affinity. An out-of-range position has no affinity. -/
def ScopeSource.columnAffinity (source : ScopeSource) (index : Nat) : Option Affinity :=
  match source.affinities with
  | some affinities => affinities[index]?.join
  | none => source.columns[index]?.map CatalogColumn.affinity

/-- The affinity of a cell in the concatenated scope, including a derived column without
an affinity. Use this instead of a catalog column's declared type for query expressions. -/
def Scope.affinityAt (scope : Scope) (position : Nat) : Option Affinity :=
  match scope.find? fun source => source.affinities.isSome && source.offset ≤ position &&
      position < source.offset + source.columns.length with
  | some source => source.columnAffinity (position - source.offset)
  | none => scope.columns[position]?.map CatalogColumn.affinity

/-- The original declaration behind a source cell. Query sources can retain a
different origin from their normalized column declaration. -/
def Scope.originTypeAt (scope : Scope) (position : Nat) : Option String :=
  match scope.find? fun source => source.originTypes.isSome && source.offset ≤ position &&
      position < source.offset + source.columns.length with
  | some source => source.originTypes.bind fun types => types[position - source.offset]?.join
  | none => scope.columns[position]?.bind (·.declaredType)

/-- Whether a cell has SQLite's FLEXNUM metadata. Ordinary catalog columns and
out-of-range positions return false. -/
def Scope.flexibleNumericAt (scope : Scope) (position : Nat) : Bool :=
  (scope.find? fun source => !source.flexibleNumeric.isEmpty && source.offset ≤ position &&
    position < source.offset + source.columns.length).any fun source =>
      (source.flexibleNumeric[position - source.offset]?).getD false

/-- The number of cells before the source at {lit}`index` of the query's own sources
({name}`Scope.inner`): its offset, or the number of cells of the whole scope for an index past
their end. -/
def Scope.cellsBefore (scope : Scope) (index : Nat) : Nat :=
  (scope.inner[index]?.map (·.offset)).getD scope.columns.length

/-- The columns of a source with their positions in the joined row that pass the filter
on their positions in the source. -/
def ScopeSource.placedColumns (source : ScopeSource) (keep : Nat → Bool) : List (Nat × CatalogColumn) :=
  ((source.columns.mapIdx fun index column => (index, column)).filter (keep ·.1)).map
    fun (index, column) => (source.offset + index, column)

/-- The columns that {lit}`*` reads, with their positions in the concatenated row: every
column of every source with visible names among the query's own sources ({name}`Scope.inner`), except a trigger's rows,
that is not merged ({name}`ScopeSource.merged`) or hidden ({name}`ScopeSource.hidden`). -/
def Scope.visible (scope : Scope) : List (Nat × CatalogColumn) :=
  (scope.inner.filter (fun source => source.namesVisible && !source.trigger)).flatMap fun source =>
    source.placedColumns fun index => !source.merged.contains index && !source.hidden.contains index

/-- A declared column takes precedence over any of SQLite's three rowid
spellings. The implicit slot is available only when this scan supplies it. -/
@[simp] def ScopeSource.lookupIndex (source : ScopeSource) (name : Identifier) : Option Nat :=
  match source.rowidIndex with
  | none => columnPosition source.columns name
  | some index => columnPosition source.columns name <|>
      (if rowidName name && index < source.columns.length then some index else none)

/-- The positions in the concatenated row of the columns that an unqualified name
names: the first column with the folded name in each visible source that has one and is no trigger's
row, unless that column is merged ({name}`ScopeSource.merged`). One position is a name; none is a missing
name; two or more are SQLite's {lit}`ambiguous column name`. -/
def Scope.matches (scope : Scope) (name : Identifier) : List Nat :=
  (scope.filter (fun source => source.namesVisible && !source.trigger)).flatMap fun source =>
    (((source.lookupIndex name).filter (!source.merged.contains ·)).map (source.offset + ·)).toList

/-! The sources that the {lit}`GROUP BY` and {lit}`ORDER BY` terms of a query can name (ADR 0019, D4; checked
natively with SQLite 3.51.0). -/

/-- The sources that the {lit}`GROUP BY` and {lit}`ORDER BY` terms of a query can name: its own sources
and the rows of a trigger. SQLite resolves these terms without the columns of the queries around it,
so a term that names one is {lit}`no such column` (checked natively with 3.51.0), while the rows
{lit}`NEW` and {lit}`OLD` of a trigger stay visible. -/
def Scope.ownSources (scope : Scope) : Scope := scope.filter fun source => source.depth == 0 || source.trigger

/-! Unqualified names can refer to several columns merged by a join. -/

/-- The resolution of an unqualified name over a scope: no column, two columns that no
join merges, or the position of the first column of the name with the positions whose
coalesce the name reads; one position is that column itself. -/
inductive NameResolution where
  /-- No source has a column of the name. -/
  | missing
  /-- Two sources have a column of the name that no join merged: SQLite's
  {lit}`ambiguous column name`. -/
  | ambiguous
  /-- The name: {lit}`first` is the position of its first column, and {lit}`reads` the
  positions of the columns that it reads, as their coalesce when there are several. -/
  | found (first : Nat) (reads : List Nat)
  deriving Repr, DecidableEq

/-- One step of {lit}`Scope.resolveName`: the next source after the result so far. A
column of the name in the first source with one gives it; a later one changes the result
only when the source's join merged it, by its {name}`MergeRule`, and makes the name
ambiguous otherwise. -/
def Scope.resolveStep (name : Identifier) (result : NameResolution) (source : ScopeSource) : NameResolution :=
  match source.lookupIndex name, result with
  | none, result => result
  | some index, .missing => .found (source.offset + index) [source.offset + index]
  | some _, .ambiguous => .ambiguous
  | some index, .found first reads =>
    if source.merged.contains index then match source.mergeRule with
      | .keepLeft => .found first reads
      | .takeRight => .found first [source.offset + index]
      | .coalesce => .found first (reads ++ [source.offset + index])
    else .ambiguous

/-- Resolve an unqualified name over the sources of one depth from left to right
({name}`Scope.resolveStep`); sources with hidden names and a trigger's rows are not among them. -/
def Scope.resolveAt (scope : Scope) (name : Identifier) (depth : Nat) : NameResolution :=
  scope.foldl (fun result source =>
    if source.namesVisible && source.depth == depth && !source.trigger then Scope.resolveStep name result source else result) .missing

/-- One more than the largest depth of the scope's sources; 1 for an empty scope. -/
def Scope.depths (scope : Scope) : Nat :=
  scope.foldl (fun bound source => max bound (source.depth + 1)) 1

/-- Resolve an unqualified name as SQLite does (checked on native 3.51.0): in the query's own
sources first, then in those of each query around it, outward; the first depth with a column
of the name gives the result ({name}`Scope.resolveAt`). Over the sources of one depth, from left
to right ({name}`Scope.resolveStep`), the first source with a column of the folded name gives
that column; a later one changes the result only when its join merged the name; a later one
that did not merge it makes the name ambiguous. -/
def Scope.resolveName (scope : Scope) (name : Identifier) : NameResolution :=
  (((List.range scope.depths).map (scope.resolveAt name)).find? (· != .missing)).getD .missing

/-- Whether a visible, qualified source has the folded name. -/
def ScopeSource.named (source : ScopeSource) (name : Identifier) : Bool :=
  source.namesVisible && source.qualified && source.name.sameName name

/-- Whether a source of the query's own sources ({name}`Scope.inner`) that is no trigger's row
has the folded name. -/
def Scope.hasSource (scope : Scope) (name : Identifier) : Bool :=
  scope.inner.any fun source => source.named name && !source.trigger

/-- Whether a source with the folded name has a rowid ({name}`ScopeSource.hasRowid`). -/
def Scope.rowidSource (scope : Scope) (name : Identifier) : Bool :=
  scope.any fun source => source.named name && source.hasRowid

/-- A schema qualifier selects a table or stored view by its owner, even under
an alias. For example, {lit}`main.z.a` names a column of {lit}`main.t AS z`. -/
def ScopeSource.inSchema (source : ScopeSource) : Option Identifier → Bool
  | none => true
  | some schema => match source.role with
    | .baseTable | .initialTable | .storedView =>
      match source.qualifier with
      | .ignoreSchema => true
      | .noSchema => false
      | .owner =>
        if source.initial then source.schema == .main && schema.isInitialSchema
        else schema.sameName source.schemaName
    | .commonTable | .derivedTable | .tableFunction | .proposedRow | .triggerRow => false

/-- Keep the sources that the schema qualifier can name. An absent qualifier
keeps the whole scope, including derived tables. -/
def Scope.inSchema (scope : Scope) : Option Identifier → Scope
  | none => scope
  | some schema => scope.filter (·.inSchema (some schema))

/-- Resolve the qualified name {lit}`source.column` as SQLite does (checked on native 3.51.0):
as an unqualified name ({name}`Scope.resolveName`) over only the sources with the folded
name {lit}`source`, so a column of two such sources that no join merged is SQLite's
{lit}`ambiguous column name`, and merged columns are visible. When a trigger's row has the name
(ADR 0018, D5), SQLite's {lit}`lookupName` tries it after the query's own sources and before
the queries around it: the query's own sources with the name first, then the trigger's row,
then the sources further out. Checked natively: in a trigger on {lit}`t(a, b)`,
{lit}`(SELECT new.a FROM log new)` reads {lit}`log.a`, and {lit}`(SELECT new.b FROM log new)`
reads the trigger's {lit}`NEW.b`, as {lit}`log` has no column {lit}`b`. -/
def Scope.resolveQualified (scope : Scope) (source column : Identifier) : NameResolution :=
  let named := scope.filter (·.named source)
  let real := named.filter (!·.trigger)
  match named.filter (·.trigger) with
  | [] => Scope.resolveName real column
  | rows => match Scope.resolveAt real column 0 with
    | .missing => match Scope.resolveName (rows.map fun row => { row with depth := 0, trigger := false }) column with
      | .missing => Scope.resolveName (real.filter (·.depth != 0)) column
      | .ambiguous => .ambiguous
      | .found first reads => .found first reads
    | .ambiguous => .ambiguous
    | .found first reads => .found first reads

/-- Resolve the name {lit}`schema.source.column`, or {lit}`source.column` without a schema, over
the sources that the qualifier names ({name}`Scope.inSchema`), as {name}`Scope.resolveQualified`. -/
def Scope.resolveSchemaQualified (scope : Scope) (source column : Identifier) (schema : Option Identifier) :
    NameResolution :=
  (scope.inSchema schema).resolveQualified source column

/-- The columns of {lit}`source.*` with their positions in the concatenated row: every
column that is not hidden ({name}`ScopeSource.hidden`) of every source of the query's own
sources with the folded name, in order, merged columns included; none when no such source has
the name. -/
def Scope.starColumns? (scope : Scope) (name : Identifier) : Option (List (Nat × CatalogColumn)) :=
  if scope.hasSource name then
    some ((scope.inner.filter (·.named name)).flatMap fun source => source.placedColumns (!source.hidden.contains ·))
  else none

/-! The facts that a name trace reads from a scope: the source and the column that a position of
the joined row stands for, and the names that a scope offers as candidates. The functions only read
the scope that the resolver built; they decide no name. -/

/-- The reference of the source at an index of the scope. -/
def ScopeSource.reference (source : ScopeSource) (index : Nat) : SourceRef :=
  { kind := source.role, name := source.name, index, depth := source.depth,
    position := source.catalogPosition, query := source.queryIndex, aliased := source.aliased, origin := source.origin }

/-- The column at an index of a source with the facts that the source holds. The constraints of a
catalog column are added from the catalog after the resolution ({lit}`NameTrace.withConstraints`). -/
def ScopeSource.boundColumn (source : ScopeSource) (index : Nat) (column : CatalogColumn) : BoundColumn :=
  let declared := match source.role with
    | .baseTable | .initialTable | .proposedRow | .triggerRow => true
    | .storedView | .commonTable | .derivedTable | .tableFunction => false
  { position := source.offset + index, index, name := column.name, declaredType := column.declaredType,
    affinity := source.columnAffinity index, collation := column.collation,
    origin := if source.rowidIndex == some index && source.hidden.contains index then
        .inferred column.declaredType
      else if declared then
        .declared { primaryKey := false, unique := false, foreignKey := false, notNull := column.notNull }
      else .inferred ((source.originTypes.bind (·[index]?)).join) }

/-- The binding of the column at an index of the source at an index of the scope. -/
def ScopeSource.binding (source : ScopeSource) (sourceIndex index : Nat) (column : CatalogColumn) : Binding :=
  { source := source.reference sourceIndex, column := source.boundColumn index column }

/-- The sources of the scope with their indexes: the index of a source is its position among the
sources of the same depth, in order, so it is the position in the {lit}`FROM` list of the query
that owns the source. -/
def Scope.indexed (scope : Scope) : List (Nat × ScopeSource) :=
  scope.mapIdx fun position source =>
    (((scope.take position).filter (·.depth == source.depth)).length, source)

/-- The columns of a source as candidates, from the ones that the filter keeps. -/
def ScopeSource.candidates (source : ScopeSource) (sourceIndex : Nat) (keep : Nat → Bool) : List Candidate :=
  (source.columns.mapIdx fun index column => (index, column)).filterMap fun (index, column) =>
    if keep index then some (.column (source.binding sourceIndex index column)) else none

/-- The bindings of the positions that a name reads, each in the source whose cells hold it. -/
def Scope.bindingsAt (scope : Scope) (reads : List Nat) : List Binding :=
  reads.filterMap fun position =>
    scope.indexed.findSome? fun (sourceIndex, source) =>
      if source.offset ≤ position && position < source.offset + source.columns.length then
        (source.columns[position - source.offset]?).map (source.binding sourceIndex (position - source.offset))
      else none

/-- Every column that an unqualified name may stand for: the columns of the sources with visible
names that no join merged away, outward from the query. -/
def Scope.columnCandidates (scope : Scope) : List Candidate :=
  (scope.indexed.filter fun (_, source) => source.namesVisible && !source.trigger).flatMap fun (sourceIndex, source) =>
    source.candidates sourceIndex (!source.merged.contains ·)

/-- The sources that a qualifier may name under a schema qualifier, as candidates. -/
def Scope.sourceCandidates (scope : Scope) (schema : Option Identifier := none) : List Candidate :=
  (scope.indexed.filter fun (_, source) => source.namesVisible && source.qualified && source.inSchema schema).map
    fun (sourceIndex, source) => .source (source.reference sourceIndex)

/-- The columns of the sources that a qualifier names under a schema qualifier, as candidates for
the column name. -/
def Scope.qualifiedCandidates (scope : Scope) (qualifier : Identifier) (schema : Option Identifier := none) :
    List Candidate :=
  (scope.indexed.filter fun (_, source) => source.named qualifier && source.inSchema schema).flatMap
    fun (sourceIndex, source) => source.candidates sourceIndex fun _ => true

/-- The candidates for an ambiguous name: the columns with the name of the first depth that has
the name ({name}`Scope.resolveAt`), among the sources that a qualifier and a schema leave. -/
def Scope.ambiguousCandidates (scope : Scope) (name : Identifier) (qualifier : Option Identifier := none)
    (schema : Option Identifier := none) : List Candidate :=
  let kept := scope.indexed.filter fun (_, source) =>
    source.namesVisible && !source.trigger && source.inSchema schema && qualifier.all source.named
  let depth := ((List.range scope.depths).find? fun depth =>
    Scope.resolveAt (kept.map (·.2)) name depth != .missing).getD 0
  (kept.filter fun (_, source) => source.depth == depth).flatMap fun (sourceIndex, source) =>
    source.candidates sourceIndex fun index => source.lookupIndex name == some index

/-- The reference of the nearest source that a qualifier names under a schema qualifier: the first
one at the smallest depth. A name that is bound takes its source from its binding; this is for a
qualifier whose column is missing, when the resolver selects no source. -/
def Scope.nearestSourceNamed? (scope : Scope) (qualifier : Identifier) (schema : Option Identifier := none) :
    Option SourceRef :=
  ((scope.indexed.filter fun (_, source) => source.named qualifier && source.inSchema schema).foldl
    (fun best (sourceIndex, source) => match best with
      | some (_, nearest) => if source.depth < nearest.depth then some (sourceIndex, source) else best
      | none => some (sourceIndex, source)) none).map fun (sourceIndex, source) => source.reference sourceIndex

/-- The reference of the first source of the query itself that a qualifier names, with a trigger's
rows left out, as {lit}`x.*` reads it ({name}`Scope.starColumns?`). -/
def Scope.innerSourceNamed? (scope : Scope) (qualifier : Identifier) : Option SourceRef :=
  (scope.indexed.find? fun (_, source) => source.depth == 0 && source.named qualifier && !source.trigger).map
    fun (sourceIndex, source) => source.reference sourceIndex

/-- The sources of the query itself that {lit}`x.*` could name, as candidates. -/
def Scope.innerSourceCandidates (scope : Scope) : List Candidate :=
  (scope.indexed.filter fun (_, source) =>
    source.depth == 0 && source.namesVisible && source.qualified && !source.trigger).map
    fun (sourceIndex, source) => .source (source.reference sourceIndex)

/-- The aliases of result columns as candidates for a name, each with the position of its result
column; a result column without an alias gives none. -/
def aliasCandidates (aliases : List (Option Identifier)) : List Candidate :=
  (aliases.mapIdx fun position alias => alias.map (Candidate.resultAlias · position)).filterMap id

/-! The occurrences that the resolution of an expression records: an unqualified column name, a
qualified name with its qualifier and schema, and a comparison. The functions build the record from
the facts that the resolver has already decided; the resolver, not the record, makes the decision. -/

/-- What an unqualified name that no column has is: a rowid name that a source with visible names
and a rowid makes a model restriction, a double-quoted string that is a text literal when
{lit}`dqs` is on, an unquoted {lit}`TRUE` or {lit}`FALSE`, else SQLite's {lit}`no such column`. -/
def missingUse (dqs : Bool) (scope : Scope) (name : Identifier) (quote : Syntax.QuoteKind) : MissingUse :=
  if rowidName name && scope.any (fun source => source.namesVisible && source.hasRowid) then .rowidName
  else if quote == .double && dqs then .textLiteral
  else if quote == .none && booleanKeywordName name then .booleanKeyword
  else .error

/-- The occurrence of an unqualified column name at the node of the name. -/
def Scope.identifierOccurrence (name : Identifier) (quote : Syntax.QuoteKind) (result : NameResult) :
    NameOccurrence :=
  { path := [], role := .columnReference, name := some name, quote := some quote, result }

/-- The occurrence of the column part of a qualified name, at part {lit}`1` of the node. -/
def Scope.columnOccurrence (column : Identifier) (result : NameResult) : NameOccurrence :=
  { path := [1], role := .columnReference, name := some column, result }

/-- The occurrences of the schema (part {lit}`2`) and the source (part {lit}`0`) of a qualified name.
The source is the one that the resolver selected ({lit}`chosen`, the source of the binding of the
name), else the nearest source with the name ({name}`Scope.nearestSourceNamed?`), else it is missing
with the sources that the schema qualifier leaves ({name}`Scope.inSchema`) as candidates. -/
def Scope.qualifierOccurrences (scope : Scope) (source : Identifier) (schema : Option Identifier)
    (chosen : Option SourceRef) : NameTrace :=
  (schema.toList.map fun name =>
    { path := [2], role := .qualifier, name := some name,
      result := .schema (knownSchemaName name || scope.any (·.inSchema (some name))) }) ++
  [{ path := [0], role := .qualifier, name := some source,
     result := match chosen <|> scope.nearestSourceNamed? source schema with
       | some found => .source found
       | none => .missing .error (scope.sourceCandidates schema) : NameOccurrence }]

/-- The occurrence of the qualifier of {lit}`x.*` at the node of the qualifier. -/
def Scope.starQualifierOccurrence (scope : Scope) (source : Identifier) : NameOccurrence :=
  { path := [], role := .qualifier, name := some source,
    result := match scope.innerSourceNamed? source with
      | some found => .source found
      | none => .missing .error scope.innerSourceCandidates }

/-- The occurrence of the alias that a result column declares, at {lit}`[0, column, 1]`. -/
def resultAliasOccurrence (column : Nat) (alias : Identifier) : NameOccurrence :=
  { path := [0, column, 1], role := .resultAlias, name := some alias, result := .declares }

/-- The occurrence of a name in {lit}`GROUP BY` or {lit}`ORDER BY` that names the result column at
{lit}`column` by its alias, at the node of the term. -/
def aliasUseOccurrence (name : Identifier) (quote : Syntax.QuoteKind) (column : Nat) : NameOccurrence :=
  { path := [], role := .columnReference, name := some name, quote := some quote, result := .resultColumn column }

/-- The occurrence of a comparison at the node of the comparing expression, with the affinity and
the collation that the resolver applied. -/
def comparisonOccurrence (form : ComparisonForm) (affinity : Option Affinity) (collation : Collation) :
    NameOccurrence :=
  { path := [], role := .comparisonSite, name := none, result := .compared form affinity collation }

/-! Questions about an expression as written over the sources in scope, which resolution
asks before it resolves the expression: whether it names a result column alias, and
whether it reads a column. -/

mutual
/-- Whether an expression names a result column alias: an identifier that names no
column of the query's own sources ({name}`Scope.inner`) but, after ASCII folding, is one of
{lit}`aliases`, which in a subquery also holds the aliases of the queries around it. SQLite
resolves such a name in {lit}`WHERE` and inside {lit}`ORDER BY` expressions to the
aliased result expression, before the double-quoted string fallback. -/
def namesAlias (scope : Scope) (aliases : List Identifier) : Syntax.Expr → Bool
  | .identifier name _ => (scope.inner.matches name).isEmpty &&
      aliases.any (·.sameName name)
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right =>
    namesAlias scope aliases left || namesAlias scope aliases right
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ | .inQuery operand .. =>
    namesAlias scope aliases operand
  | .call _ arguments => namesAliasIn scope aliases arguments
  | .inList operand values _ => namesAlias scope aliases operand || namesAliasIn scope aliases values
  | .between operand low high _ =>
    namesAlias scope aliases operand || namesAlias scope aliases low || namesAlias scope aliases high
  | .caseOf operands _ => namesAliasIn scope aliases operands
  | .concatenate left right => namesAlias scope aliases left || namesAlias scope aliases right
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .callStar _ | .qualified .. | .exists _
  | .subquery _ | .raise .. => false

/-- Whether some argument names a result column alias ({name}`namesAlias`). -/
def namesAliasIn (scope : Scope) (aliases : List Identifier) : List Syntax.Expr → Bool
  | [] => false
  | argument :: rest => namesAlias scope aliases argument || namesAliasIn scope aliases rest
end

mutual
/-- Whether an expression names a column in scope: an identifier with the folded name of
a column, or a qualified name of one, anywhere in the expression, or a subquery, which can read
the row. A write value that names a column depends on the row. -/
def mentionsColumn (scope : Scope) : Syntax.Expr → Bool
  | .identifier name _ => !(scope.matches name).isEmpty
  | .qualified source column schema => scope.resolveSchemaQualified source column schema != .missing
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right =>
    mentionsColumn scope left || mentionsColumn scope right
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ =>
    mentionsColumn scope operand
  | .exists _ | .inQuery .. | .subquery _ => true
  | .call _ arguments => mentionsColumnIn scope arguments
  | .inList operand values _ => mentionsColumn scope operand || mentionsColumnIn scope values
  | .between operand low high _ => mentionsColumn scope operand || mentionsColumn scope low || mentionsColumn scope high
  | .caseOf operands _ => mentionsColumnIn scope operands
  | .concatenate left right => mentionsColumn scope left || mentionsColumn scope right
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .callStar _ | .raise .. => false

/-- Whether some argument names a column in scope ({name}`mentionsColumn`). -/
def mentionsColumnIn (scope : Scope) : List Syntax.Expr → Bool
  | [] => false
  | argument :: rest => mentionsColumn scope argument || mentionsColumnIn scope rest
end

mutual
/-- Whether an expression has a qualified name {lit}`source.column` anywhere, which SQLite
refuses in a key term of CREATE INDEX. -/
def Syntax.Expr.hasQualifiedName : Syntax.Expr → Bool
  | .qualified .. => true
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right =>
    left.hasQualifiedName || right.hasQualifiedName
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ | .inQuery operand .. =>
    operand.hasQualifiedName
  | .call _ arguments => Syntax.Expr.anyQualifiedName arguments
  | .inList operand values _ => operand.hasQualifiedName || Syntax.Expr.anyQualifiedName values
  | .between operand low high _ => operand.hasQualifiedName || low.hasQualifiedName || high.hasQualifiedName
  | .caseOf operands _ => Syntax.Expr.anyQualifiedName operands
  | .concatenate left right => left.hasQualifiedName || right.hasQualifiedName
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .callStar _ | .identifier .. | .exists _
  | .subquery _ | .raise .. => false

/-- Whether some argument has a qualified name ({name}`Syntax.Expr.hasQualifiedName`). -/
def Syntax.Expr.anyQualifiedName : List Syntax.Expr → Bool
  | [] => false
  | argument :: rest => argument.hasQualifiedName || Syntax.Expr.anyQualifiedName rest
end

end Belay.Sqlite.Model
