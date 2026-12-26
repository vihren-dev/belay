module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Row inputs of an already resolved SELECT. -/

namespace Belay.Sqlite.Model

/-- Look up a current table by its owner and local position. Return none for
an absent slot, an absent object or an object of a different kind. -/
def TableRef.read (ref : TableRef) (images : Schemas Database) : Option Table :=
  (images.get ref.schema).bind fun image => image.table ref.position

/-- Fetch a scan and its explicit indexes. Rebase each index to the scan
operand so the evaluator sees the same possible access orders as at home.
This observation has no initial image. -/
def scanInput (images : Schemas Database) (input : ObjectRef × Nat) :
    Option ((Identifier × Table) × Catalog) := do
  let (ref, operand) := input
  let .current owner := ref.origin | none
  let image ← images.get owner
  let object ← image.catalog[ref.position]?
  let table ← TableRef.read ⟨owner, ref.position⟩ images
  let indexes := image.catalog.filterMap fun obj => match obj.entry with
    | .index index => if index.table == ref.position then
        some { obj with entry := .index { index with table := operand } } else none
    | .table _ | .view _ | .trigger _ => none
  return ((object.name, table), indexes)

/-- Supply the existing evaluator with its positional operands. For example,
two scans of the same table occupy two positions and share their rows.
Names can repeat. Never use this transient frame for lookup by name,
validation or publication as a database. Failure identifies the first
invalid FROM operand, counting from one. -/
def SchemaRead.frame (read : SchemaRead) (images : Schemas Database) : Except Nat Database := do
  let scans ← read.inputs.zipIdx.mapM fun input =>
    match scanInput images input with
    | some scan => Except.ok scan
    | none => Except.error (input.2 + 1)
  let frame := Database.ofTables (scans.map Prod.fst)
  return { frame with catalog := frame.catalog ++ scans.flatMap Prod.snd }

end Belay.Sqlite.Model
