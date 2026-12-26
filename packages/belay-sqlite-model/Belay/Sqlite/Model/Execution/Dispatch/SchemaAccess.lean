module

public import Belay.Sqlite.Model.Execution.Dispatch.SystemStep
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Resolve transaction requests before stepping. The journal acquires
MAIN before TEMP, independently of join order and row counts. -/

namespace Belay.Sqlite.Model

/-- The access requested from every open pager, in slot order. -/
abbrev Requests := Schemas FileAccess

namespace Requests

/-- A statement such as SELECT 1 needs no transaction opcode. -/
def empty : Requests := Schemas.pair .unlocked .unlocked

/-- Combine the accesses of the top-level program and its subprograms. -/
def need (r : Requests) (slot : SchemaId) (access : FileAccess) : Requests :=
  match r.get slot with
  | none => r
  | some held => (r.replace slot (SqliteSystem.acquire held access)).getD r

/-- Local table positions precede the scan operands for the other slots.
Only an operand actually referenced by a query needs read access. -/
def reads (r : Requests) (catalogs : Schemas Catalog) (slot : SchemaId)
    (queries : List Resolved.Query) : Requests := Id.run do
  if queries.isEmpty then return r
  let base := ((catalogs.get slot).getD []).length
  let inputs := (ReadEnvironment.forWrite catalogs slot).inputs
  let mut result := r
  for query in queries do
    for term in query.sources do
      match term.source with
      | .table i | .rowidTable i =>
        if i < base then result := result.need slot .reader
        else if let some ⟨.current owner, _⟩ := inputs[i - base]? then
          result := result.need owner .reader
      | .pragma _ => result := result.need slot .reader
      | .initialTable _ | .each .. | .subquery .. => pure ()
  return result

/-- Rules already contain the closure of reachable trigger programs,
including those fired by foreign key actions. -/
def triggers (r : Requests) (catalogs : Schemas Catalog) (rules : Option Resolved.WriteRules) :
    Requests := Id.run do
  let some rules := rules | return r
  let mut result := r
  for program in rules.programs do
    for step in program.body do
      match step with
      | .insert _ _ _ _ qs slot | .update _ _ _ qs slot | .delete _ _ qs slot =>
        result := (result.need slot .reserved).reads catalogs slot qs
      | .query q qs => result := result.reads catalogs program.targetSchema (q :: qs)
      | .raise .. => pure ()
  return result

/-- Some metadata statements verify every open schema, others inspect
only a specific table. An empty foreign key list scans no b-tree. -/
def pragma (catalogs : Schemas Catalog) (slot : SchemaId) (allOpen : Requests)
    (p : Syntax.Pragma) (schema : Option Identifier) : Requests :=
  let one := empty.need slot .reader
  let catalog := (catalogs.get slot).getD []
  match p with
  | .setting .. => empty
  | .check .. | .tableInfo .. => if schema.isSome then one else allOpen
  | .foreignKeyList name | .foreignKeyCheck (some name) =>
    if (catalog.foreignKeyListRows name).isEmpty then empty else one
  | .foreignKeyCheck none =>
    if catalog.any fun obj => match obj.entry with
      | .table table => !table.foreignKeys.isEmpty
      | .index _ | .view _ | .trigger _ => false
    then one else empty

/-- A missing object with IF EXISTS verifies just the named open
schema, or every open schema when no name was supplied. -/
def missing (catalogs : Schemas Catalog) (allOpen : Requests) (schema : Option Identifier) : Requests :=
  match schema with
  | none => allOpen
  | some name =>
    match catalogs.named name with
    | none => empty
    | some slot => empty.need slot ((allOpen.get slot).getD .unlocked)

end Requests

/-- Compute the transaction opcodes of this prepared statement. For
example, an INSERT into TEMP from MAIN reads MAIN and writes TEMP. -/
def SchemaPlan.requests (plan : SchemaPlan) (h : SqliteHandle) (sql : Syntax.Statement) : Requests :=
  let catalogs := h.session.state.database.map Database.catalog
  let slot := plan.slot
  let opened := h.bindings.temp.opened
  let allOpen := Schemas.pair FileAccess.reader (if opened then .reader else .unlocked)
  let access := SqliteSystem.request sql plan.statement
  let target := Requests.empty.need slot access
  match plan.statement with
  | .begin =>
    if h.session.state.snapshot.isSome then Requests.empty
    else Schemas.pair access (if opened then access else .unlocked)
  | .commit | .rollback | .setting .. | .prepareError .. => Requests.empty
  | .drop [] _ =>
    match sql with
    | .dropIndex _ _ schema | .dropTrigger _ _ schema | .dropTable _ _ schema | .dropView _ _ schema =>
      Requests.missing catalogs allOpen schema
    | _ => target
  | .query q qs =>
    if let .pragma p schema := sql then Requests.pragma catalogs slot allOpen p schema
    else Requests.empty.reads catalogs slot (q :: qs)
  | .insert _ _ _ qs rules | .upsert _ _ _ _ _ qs rules | .update _ _ _ _ qs rules
  | .delete _ _ _ qs rules => (target.reads catalogs slot qs).triggers catalogs rules
  | .createTableAs _ _ _ _ q qs => target.reads catalogs slot (q :: qs)
  | .insertSelect _ _ q _ _ _ qs rules => (target.reads catalogs slot (q :: qs)).triggers catalogs rules
  | .drop (position :: _) rules =>
    let base := target.triggers catalogs rules
    match (catalogs.get slot).bind (·[position]?) with
    | some { name, entry := .table _, .. } =>
      if (plan.bindings.onTable catalogs.temp slot name).isEmpty then base else base.need .temp .reserved
    | _ => base
  | .rewrite .. | .dropColumn .. => target.need .temp .reserved
  | .createTable .. | .createIndex .. | .createView .. | .createTrigger .. | .addColumn .. => target

end Belay.Sqlite.Model
