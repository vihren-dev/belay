module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! A prepared statement belongs to one open connection. -/

namespace Belay.Sqlite.Model

/-- A resolved statement and the catalogs needed to execute it. A prepared
program may be reused only while its referenced schemas are unchanged. -/
structure SchemaPlan where
  /-- Local catalog for mutation and target checks. -/
  slot : SchemaId
  /-- Physical inputs in addition to the local catalog. -/
  inputs : List ObjectRef
  /-- Program using local write positions and bound read operands. -/
  statement : Resolved.Statement
  /-- Settings and local catalog predicted by resolution. -/
  after : ResolveState
  /-- Unqualified integrity checks visit each image with its own local keys. -/
  checkAll : Bool
  /-- TEMP trigger bindings after preparation. -/
  bindings : TriggerBindings
  /-- The private definitions rewritten by a MAIN rename, installed
  only when the local operation succeeds. -/
  privateEdit : Option Catalog := none

/-- The legacy API does not save SQL for automatic reprepare. -/
inductive PrepareApi where
  /-- sqlite3_prepare and sqlite3_prepare16. -/
  | v1
  /-- sqlite3_prepare_v2 and its UTF-16 equivalent. -/
  | v2
  /-- sqlite3_prepare_v3 without extra flags, including UTF-16. -/
  | v3
  deriving DecidableEq, Repr

/-- Access held between calls in the rollback journal. A deferred transaction can be
open without having accessed the file. -/
inductive FileAccess where
  /-- No lock. The next access sees the latest committed image. -/
  | unlocked
  /-- A stable read snapshot. -/
  | reader
  /-- A writer that still admits new readers. -/
  | reserved
  /-- A writer waiting for existing readers after a busy commit. -/
  | pending
  /-- A writer that excludes readers. -/
  | exclusive
  deriving DecidableEq, Repr

/-- A live statement retains its syntax and resolved plan across resets.
The caller supplies current bindings separately at each execution. -/
structure PreparedSql where
  /-- Syntax saved at preparation. -/
  sql : Syntax.Statement
  /-- Repreparation behavior. -/
  api : PrepareApi
  /-- Resolution before the most recent execution, or at preparation. -/
  plan : SchemaPlan
  /-- Transaction requests are compiled with the set of open pagers at preparation. -/
  wanted : Schemas FileAccess
  /-- Schema versions checked by the program, including shadowing slots. -/
  dependencies : List (SchemaId × Nat)
  /-- A local change of settings or schema can expire statements immediately. -/
  expired : Bool := false

end Belay.Sqlite.Model
