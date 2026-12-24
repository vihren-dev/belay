module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The kinds of sources that a scope has. A scope source carries its kind so that a name
trace can say what a name resolved to. -/

namespace Belay.Sqlite.Model

/-- What kind of object a source of a scope is. -/
inductive SourceKind where
  /-- A table of the catalog. -/
  | baseTable
  /-- A table of the fixed initial database of a two-state query, written {lit}`before.t`. -/
  | initialTable
  /-- A stored view of the catalog. -/
  | storedView
  /-- A {lit}`WITH` definition of the statement. -/
  | commonTable
  /-- A subquery in {lit}`FROM`. -/
  | derivedTable
  /-- A table-valued function such as {lit}`json_each`, or a table-valued pragma. -/
  | tableFunction
  /-- The row that an upsert proposed, named {lit}`excluded`. -/
  | proposedRow
  /-- The {lit}`NEW` or {lit}`OLD` row of a trigger. -/
  | triggerRow
  deriving Repr, DecidableEq

/-! The data types of the name trace: for each name of a statement, what the model's resolver
decided. A client such as the editor reads the trace to describe a name; the trace changes no
resolved statement. A trace lists the occurrences in the order in which the resolver reaches them. -/

/-- One source of a scope as a name sees it. -/
structure SourceRef where
  /-- What the source is. -/
  kind : SourceKind
  /-- The name that qualifies its columns: the alias as written, else the table name as declared. -/
  name : Identifier
  /-- The position of the source among the sources of its query, in the order of its {lit}`FROM`
  list; the {lit}`depth` tells which query that is. -/
  index : Nat
  /-- How many queries out the source is: 0 for a source of the query that holds the name. -/
  depth : Nat
  /-- The catalog position of a table or view that the source reads, also for the proposed row of an
  upsert, which has the columns of the written table; none for any other source. -/
  position : Option Nat := none
  /-- The index of the query that supplies a view, a {lit}`WITH` definition or a derived table. -/
  query : Option Nat := none
  /-- Whether the table was written with an alias, so that a qualifier names the alias and not the table. -/
  aliased : Bool := false
  /-- The slot and observation time of the catalog position. Ignore it for sources without an owner. -/
  origin : Origin := .current .main
  deriving Repr, DecidableEq

/-- The constraints of a column of a catalog table. -/
structure ColumnConstraints where
  /-- Whether the column is part of the primary key. -/
  primaryKey : Bool
  /-- Whether the column is part of a UNIQUE constraint. -/
  unique : Bool
  /-- Whether the column is part of a foreign key of its table. -/
  foreignKey : Bool
  /-- Whether the column declares NOT NULL. -/
  notNull : Bool
  deriving Repr, DecidableEq

/-- Where the facts of a bound column come from. -/
inductive ColumnOrigin where
  /-- A column that a catalog table declares, with its constraints. -/
  | declared (constraints : ColumnConstraints)
  /-- A column of a derived table, view or {lit}`WITH` definition; the declared type is followed. -/
  | inferred (originType : Option String)
  deriving Repr, DecidableEq

/-- A column that a name binds. -/
structure BoundColumn where
  /-- The position of the column in the joined row of the scope. -/
  position : Nat
  /-- The position of the column in its source. -/
  index : Nat
  /-- The name of the column in its source. -/
  name : Identifier
  /-- The declared type text in its source, or none ({name}`ColumnOrigin.inferred`). -/
  declaredType : Option String
  /-- The affinity that a comparison uses for the column; none for an expression without one. -/
  affinity : Option Affinity
  /-- The collation of the column. -/
  collation : Collation
  /-- Where these facts come from. -/
  origin : ColumnOrigin
  deriving Repr, DecidableEq

/-- A source with one of its columns. -/
structure Binding where
  /-- The source. -/
  source : SourceRef
  /-- The column. -/
  column : BoundColumn
  deriving Repr, DecidableEq

/-- Something that a missing or ambiguous name may stand for, with its scope source. -/
inductive Candidate where
  /-- A column of a source that is in scope. -/
  | column (binding : Binding)
  /-- The alias of a result column of the query, legal where result aliases are. -/
  | resultAlias (name : Identifier) (resultColumn : Nat)
  /-- A source that a qualifier could name. -/
  | source (source : SourceRef)
  /-- A table or view of the catalog that a table reference could name. -/
  | catalogObject (kind : SourceKind) (name : Identifier) (object : ObjectRef)
  deriving Repr, DecidableEq

/-- What the resolver made of a name that no column of the scope has. -/
inductive MissingUse where
  /-- SQLite's {lit}`no such column`, or {lit}`no such table`. -/
  | error
  /-- A double-quoted name that is a text literal (the double-quoted string fallback). -/
  | textLiteral
  /-- The unquoted keywords {lit}`TRUE` and {lit}`FALSE`, which are integers. -/
  | booleanKeyword
  /-- A rowid name, which the model refuses where a source has a rowid. -/
  | rowidName
  deriving Repr, DecidableEq

/-- The kind of expression that compares two values with an affinity and a collation. -/
inductive ComparisonForm where
  /-- A comparison operator. -/
  | operator (operator : Comparison)
  /-- {lit}`x IN (list)`. -/
  | inList
  /-- {lit}`x IN (query)`. -/
  | inQuery
  /-- The lower bound of {lit}`BETWEEN`. -/
  | betweenLow
  /-- The upper bound of {lit}`BETWEEN`. -/
  | betweenHigh
  /-- A {lit}`WHEN` value of {lit}`CASE` that has a base expression. -/
  | caseWhen
  deriving Repr, DecidableEq

/-- Why a name has no result. -/
inductive Unreached where
  /-- The model refuses the form: a restriction of the model. -/
  | refused
  deriving Repr, DecidableEq

/-- What the resolver decided about one occurrence. -/
inductive NameResult where
  /-- The name is bound: one binding, or several for a column that a join merged. -/
  | found (bindings : List Binding)
  /-- Two columns that no join merged have the name. -/
  | ambiguous (candidates : List Candidate)
  /-- No column has the name; the candidates are the names legal at this place. -/
  | missing (use : MissingUse) (candidates : List Candidate)
  /-- The name is a table reference or a qualifier that resolved to a source. -/
  | source (source : SourceRef)
  /-- Whether the resolver recognizes the schema qualifier, for example {lit}`temp`. -/
  | schema (known : Bool)
  /-- The name is a result alias that an {lit}`ORDER BY` or {lit}`GROUP BY` term names. -/
  | resultColumn (index : Nat)
  /-- The name declares an alias, a {lit}`WITH` definition or a column name. -/
  | declares
  /-- A comparison with the affinity and the collation that the resolver applied. -/
  | compared (form : ComparisonForm) (affinity : Option Affinity) (collation : Collation)
  /-- The resolver did not look the name up. -/
  | unreached (why : Unreached)
  deriving Repr, DecidableEq

/-- The role of an occurrence. -/
inductive NameRole where
  /-- A table, view or {lit}`WITH` definition named in {lit}`FROM` or a write. -/
  | tableReference
  /-- A column in an expression. -/
  | columnReference
  /-- A column in a column list or an assignment target. -/
  | columnTarget
  /-- The source part of {lit}`source.column`, {lit}`source.*` or {lit}`schema.source.column`. -/
  | qualifier
  /-- A table alias, a derived table alias, or a name that a {lit}`WITH` definition declares. -/
  | aliasDeclaration
  /-- The alias of a result column. -/
  | resultAlias
  /-- A comparison, with no name. -/
  | comparisonSite
  deriving Repr, DecidableEq

/-- One occurrence of a name in a statement. -/
structure NameOccurrence where
  /-- The node path in the statement as written ({lit}`NodeRestriction.path`); for a comparison,
  the path of the comparing expression. -/
  path : List Nat
  /-- Whether the path is the text of the name itself; false for a name inside a stored view, which
  has the use site of the view as its path. -/
  exact : Bool := true
  /-- The role of the occurrence. -/
  role : NameRole
  /-- The name as written; none for a comparison. -/
  name : Option Identifier
  /-- How the name was quoted, when the syntax keeps it: only for an unqualified column name. -/
  quote : Option Syntax.QuoteKind := none
  /-- What the resolver decided. -/
  result : NameResult
  deriving Repr, DecidableEq

/-- The occurrences of a statement, in the order in which the resolver reaches them. -/
abbrev NameTrace := List NameOccurrence

/-! Change the sources that a name result mentions. The name trace needs this when a source is
known under another kind after the resolution, for example the use of a stored view. -/

/-- The binding with the change applied to its source. -/
def Binding.mapSource (change : SourceRef → SourceRef) (binding : Binding) : Binding :=
  { binding with source := change binding.source }

/-- The candidate with the change applied to every source that it mentions. -/
def Candidate.mapSources (change : SourceRef → SourceRef) : Candidate → Candidate
  | .column binding => .column (binding.mapSource change)
  | .source reference => .source (change reference)
  | .resultAlias name index => .resultAlias name index
  | .catalogObject kind name object => .catalogObject kind name object

/-- The result with the change applied to every source that it mentions. -/
def NameResult.mapSources (change : SourceRef → SourceRef) : NameResult → NameResult
  | .found bindings => .found (bindings.map (·.mapSource change))
  | .ambiguous candidates => .ambiguous (candidates.map (·.mapSources change))
  | .missing use candidates => .missing use (candidates.map (·.mapSources change))
  | .source reference => .source (change reference)
  | .schema known => .schema known
  | .resultColumn index => .resultColumn index
  | .declares => .declares
  | .compared form affinity collation => .compared form affinity collation
  | .unreached why => .unreached why

/-! The constraints of the columns that a trace binds. The scopes of the resolver hold no key
and no foreign key, so the trace gets them from the catalog of the statement, once, after the
resolution: the key columns of the table at the catalog position of the source. -/

/-- The constraints of the column at {lit}`index` of the table: the table's primary key, a unique
key or a foreign key (a column constraint or a table constraint) that holds the column, and the
column's own {lit}`NOT NULL` ({lit}`notNull`, as the scope read it). -/
def CatalogTable.columnConstraints (table : CatalogTable) (index : Nat) (notNull : Bool) : ColumnConstraints :=
  { primaryKey := table.primaryKey.contains index, unique := table.uniqueKeys.any (·.contains index),
    foreignKey := table.allForeignKeys.any (·.columns.contains index), notNull }

/-- The binding whose column belongs to a table of the catalog, with the constraints of the table. A
binding of a derived column, of a source without a catalog position and of a position that is no table
stays as it is. -/
def Binding.withConstraints (catalog : Catalog) (binding : Binding)
    (other : Origin → Option Catalog := fun _ => none) : Binding :=
  let entry : Option CatalogEntry := do
    let position ← binding.source.position
    let owner ← match binding.source.origin with
      | .current .main => some catalog
      | origin => other origin
    return (← owner[position]?).entry
  match binding.column.origin, entry with
  | .declared constraints, some (.table table) =>
    { binding with column := { binding.column with
        origin := .declared (table.columnConstraints binding.column.index constraints.notNull) } }
  | .declared _, some (.view _) | .declared _, some (.index _) | .declared _, some (.trigger _)
  | .declared _, none | .inferred _, _ => binding

/-- Complete a candidate from MAIN or the catalog that {lit}`other` selects by origin. -/
def Candidate.withConstraints (catalog : Catalog) (candidate : Candidate)
    (other : Origin → Option Catalog := fun _ => none) : Candidate :=
  match candidate with
  | .column binding => .column (binding.withConstraints catalog other)
  | .resultAlias name index => .resultAlias name index
  | .source reference => .source reference
  | .catalogObject kind name object => .catalogObject kind name object

/-- Complete each bound or candidate column from its own catalog. Supply {lit}`other` beyond MAIN. -/
def NameResult.withConstraints (catalog : Catalog) (result : NameResult)
    (other : Origin → Option Catalog := fun _ => none) : NameResult :=
  match result with
  | .found bindings => .found (bindings.map (·.withConstraints catalog other))
  | .ambiguous candidates => .ambiguous (candidates.map (·.withConstraints catalog other))
  | .missing use candidates => .missing use (candidates.map (·.withConstraints catalog other))
  | .source reference => .source reference
  | .schema known => .schema known
  | .resultColumn index => .resultColumn index
  | .declares => .declares
  | .compared form affinity collation => .compared form affinity collation
  | .unreached why => .unreached why

/-- Complete the constraint facts from current MAIN. Supply {lit}`other` for
other slots and initial images. A missing catalog leaves the binding unchanged. -/
def NameTrace.withConstraints (catalog : Catalog) (trace : NameTrace)
    (other : Origin → Option Catalog := fun _ => none) : NameTrace :=
  trace.map fun occurrence => { occurrence with result := occurrence.result.withConstraints catalog other }

/-! The final form of a trace. The resolver can decide a name twice: it resolves the sources of
{lit}`FROM` again when the derived tables of a query have their columns, and the second decision
has the columns of the derived tables. The trace of a statement holds each name once, where the
resolver first reached it, with the last decision. -/

/-- The form of the comparison that a result records, or none for any other result. A
{lit}`BETWEEN` records two comparisons at one path, the lower and the upper bound. -/
def NameResult.comparisonForm : NameResult → Option ComparisonForm
  | .compared form _ _ => some form
  | .found _ | .ambiguous _ | .missing .. | .source _ | .schema _ | .resultColumn _ | .declares
  | .unreached _ => none

/-- Whether two occurrences are one name of the statement: they have the same path, the same role,
the same exactness and, for a comparison, the same form. -/
def NameOccurrence.sameNode (first second : NameOccurrence) : Bool :=
  first.path == second.path && first.role == second.role && first.exact == second.exact &&
    first.result.comparisonForm == second.result.comparisonForm

/-- The trace with each name once: an occurrence stays at the place of the first occurrence of its
node ({name}`NameOccurrence.sameNode`), and holds what the last occurrence of that node decided. -/
def NameTrace.settled (trace : NameTrace) : NameTrace :=
  trace.zipIdx.filterMap fun (occurrence, position) =>
    if (trace.take position).any (·.sameNode occurrence) then none
    else some ((trace.reverse.find? (·.sameNode occurrence)).getD occurrence)

/-! The occurrences that the resolution of a table reference records. A table reference has the
parts of {lit}`Syntax.TableReference`: child 0 the table, 1 its alias, 2 its arguments, 3 its query and
4 its schema. The functions build the record from the facts that the resolver has already decided;
the resolver, not the record, makes the decision. -/

/-- The tables and views of the catalog as candidates for the table of a table reference, each with
its origin and local catalog position. Use the default for current MAIN. Indexes and triggers have no place in {lit}`FROM`. -/
def Catalog.referenceCandidates (catalog : Catalog) (origin : Origin := .current .main) : List Candidate :=
  catalog.zipIdx.filterMap fun (object, position) => match object.entry with
    | .table _ => some (.catalogObject .baseTable object.name ⟨origin, position⟩)
    | .view _ => some (.catalogObject .storedView object.name ⟨origin, position⟩)
    | .index _ | .trigger _ => none

/-- Schema names known without consulting the connection's attachments. -/
def knownSchemaName (name : Identifier) : Bool :=
  name.isInitialSchema || name.sameName Schemas.mainName || name.sameName Schemas.tempName

/-- Record whether the resolver recognizes the schema of the table reference at {lit}`path`. -/
def schemaOccurrence (path : List Nat) (schema : Identifier) : NameOccurrence :=
  { path := path ++ [4], role := .qualifier, name := some schema, result := .schema (knownSchemaName schema) }

/-- The occurrence of the table of a table reference at {lit}`path`. -/
def tableOccurrence (path : List Nat) (table : Identifier) (result : NameResult) : NameOccurrence :=
  { path := path ++ [0], role := .tableReference, name := some table, result }

/-- The occurrence of the alias that a table reference declares. -/
def aliasOccurrence (path : List Nat) (alias : Identifier) : NameOccurrence :=
  { path := path ++ [1], role := .aliasDeclaration, name := some alias, result := .declares }

/-- The occurrences of the schema of a table reference, if it has one. -/
def Syntax.TableReference.schemaOccurrences (reference : Syntax.TableReference) (path : List Nat) : NameTrace :=
  reference.schema.toList.map (schemaOccurrence path)

/-- The occurrences of a table reference that the expansion of a view or of a {lit}`WITH` definition
(or a derived table) resolved to the source {lit}`ref`: the table as written, unless it is the empty
name of a derived table, and the alias as written. The expansion gives an unaliased use the name of
the table as its alias, so an alias equal to the table is no occurrence of its own. -/
def Syntax.TableReference.expandedOccurrences (reference : Syntax.TableReference) (path : List Nat)
    (ref : SourceRef) : NameTrace :=
  let named := !reference.table.bytes.isEmpty
  (if named then [tableOccurrence path reference.table (.source ref)] else []) ++
    (reference.alias.toList.filter fun alias => !(named && alias == reference.table)).map (aliasOccurrence path)

end Belay.Sqlite.Model
