module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import Belay.Sqlite.Model.Resolution.Select.QueryBody

public section

set_option doc.verso true

/-! Binding physical SELECT sources in a connection. -/

namespace Belay.Sqlite.Model

/-- A resolved query and the object supplying each scan. Table operands of the
query index this list, so two tables at local position zero remain distinct.
Use the result only with the catalogs against which it was resolved. -/
structure SchemaRead where
  /-- One reference per FROM source in written order, including repeated scans. -/
  inputs : List ObjectRef
  /-- The query after resolving all join conditions and result expressions. -/
  query : Resolved.Query

/-- The slot where lookup finishes. An explicit qualifier bypasses
search. Otherwise a TEMP table or view shadows MAIN. An index does not.
A view still needs expansion, even when MAIN contains a table with its name.
If no schema owns an unqualified name, finish in MAIN so normal resolution
can distinguish missing tables from unsupported system objects. -/
def tableOwner (catalogs : Schemas Catalog) (reference : Syntax.TableReference) : Option SchemaId :=
  match reference.schema with
  | some name => catalogs.named name
  | none =>
    let owns := fun (c : Catalog) =>
      (c.findTable reference.table).isSome || (c.findView reference.table).isSome
    if owns catalogs.temp then some .temp
    else if owns catalogs.main then some .main
    else match catalogs.attached.find? (fun a => owns a.value) with
      | some a => some (.attached a.slot)
      | none => some .main

/-- Resolve one physical table, retaining its local position and schema.
Derived sources and functions need their own expansion. -/
def bindTable (catalogs : Schemas Catalog) (path : List Nat) (reference : Syntax.TableReference) :
    Except SourceIssue (ObjectRef × ScopeSource) := do
  if reference.arguments.isSome || reference.query.isSome then
    throw (.value (.restriction path .subqueryHere))
  if reference.readsInitial then throw (.value (.restriction path .initialDatabase))
  let some owner := tableOwner catalogs reference |
    throw (initialIssue reference (.noSuchTable reference.table))
  let some catalog := catalogs.get owner | throw (.value (.restriction path .initialDatabase))
  let (position, source) ← (resolveTableReference catalog path reference).mapError (initialIssue reference)
  return (⟨.current owner, position⟩, source)

/-- Prepare a single SELECT block with physical table sources. For example,
{lit}`SELECT a.x, b.x FROM main.t a, temp.t b` binds both owners before
resolving expressions. A missing table gives a preparation error. -/
def resolveSchemaRead (context : ResolveContext) (catalogs : Schemas Catalog)
    (query : Syntax.Subquery) : Except SourceIssue SchemaRead := do
  if query.compound.isSome || query.commonTable.isSome || query.parent.isSome then
    throw (.value (.restriction [] .subqueryHere))
  let some first := query.source | throw (.value (.restriction [] .subqueryHere))
  if query.joins.length + 1 > maximumJoinTables then throw (.value (.prepare .tooManyTables))
  let (ref, source) ← bindTable catalogs [1] first
  let joined ← resolveAll (fun i (join : Syntax.Join) => bindTable catalogs [2, i, 1] join.source) query.joins
  let items := joined.zipIdx.map fun ((_, s), i) => (SourceItem.table (i + 1), s)
  let (pending, scope) ← (placeSourcesTraced (.table 0) source query.joins
    (query.joins.map (joinOperator ·.operator)) items 0 []).drop
  if let some issue := starIssue scope query.columns then throw (.value issue)
  let (resolved, _) ← (resolveQueryBody context.profile.dqsDml scope { later := [] } [] pending query).mapError
    SourceIssue.value
  return ⟨ref :: joined.map Prod.fst, resolved⟩

end Belay.Sqlite.Model
