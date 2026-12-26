module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Resolution.Select.SelectResolution

public section

set_option doc.verso true

/-! Binding physical SELECT sources in a connection. -/

namespace Belay.Sqlite.Model

/-- A resolved query and the object supplying each scan. Table operands of the
query index this list, so two tables at local position zero remain distinct.
Use the result only with the catalogs against which it was resolved. -/
structure SchemaRead where
  /-- Each operand identifies one table. Repeated scans share it. -/
  inputs : List ObjectRef
  /-- The query after resolving all join conditions and result expressions. -/
  query : Resolved.Query

  /-- All indexed queries use the same physical inputs. -/
  subqueries : List Resolved.Query := []

/-- Resolve all the sources of a SELECT with the ordinary query resolver.
Each source retains its owning schema through expansion and name binding. -/
def resolveSchemaRead (context : ResolveContext) (catalogs : Schemas Catalog)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery := [])
    (initial : Option Catalog := none) : Except SourceIssue SchemaRead := do
  let env := ReadEnvironment.ofCatalogs catalogs
  let (body, nested, _) ← resolveSelectDetails context catalogs.main query subqueries initial env
  return ⟨env.inputs, body, nested⟩

end Belay.Sqlite.Model
