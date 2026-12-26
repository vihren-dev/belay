module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
public import Belay.Sqlite.Model.Query.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The first unused rowid above both the live keys and the remembered high
water mark. Compute in integers so the caller can detect exhaustion. -/
def LiteralData.automaticId (rows : List Row) (mark : Int) : Int :=
  max (nextRowid rows) (mark + 1)

/-- An explicit integer wins even at exhaustion. A NULL alias gets the
automatic id before generated expressions read the cells. -/
def LiteralData.proposal (table : Table) (values : List Value) (mark : Option Int) : Row :=
  match mark with
  | none => proposedRow table values
  | some high =>
    let id := match table.shape.rowidAlias.bind (values[·]?) with
      | some (.integer n) => n
      | _ => automaticId table.rows high
    { rowid := id, values := newCells table values id }

/-- An internal write cannot change either side of a foreign key. Check
both positions because raw databases can also come from clients. -/
def Catalog.outsideLinks (catalog : Catalog) (position : Nat) : Bool :=
  catalog.foreignKeyLinks.all fun link => link.child != position && match link.parent with
    | .located parent _ => parent != position
    | .missing | .mismatch _ => true

/-- The row to publish on successful completion. A missing row is different
from an existing zero mark, even for an INSERT that selects no rows. -/
structure SequenceEntry where
  /-- Catalog position of the shared sequence table. -/
  position : Nat
  /-- Name of the automatic table with its original spelling. -/
  owner : Value
  /-- Rowid of the existing entry, absent on the first insert. -/
  slot : Option Int
  /-- Value read before the statement. -/
  original : Int

/-- Look up a single canonical sequence entry. Decline manually edited
duplicates and values that require SQLite's conversion rules. -/
def Database.sequenceEntry (database : Database) (target : Nat) : Option SequenceEntry := do
  let object ← database.catalog[target]?
  let owner := Value.text object.name.bytes
  let (position, shape) ← database.catalog.findTable Catalog.sequenceName
  guard (shape == Catalog.sequenceTable && database.catalog.outsideLinks position)
  let rows := (database.rowsAt position).filter fun row => row.values.head? == some owner
  match rows with
  | [] => return ⟨position, owner, none, 0⟩
  | [row] =>
    let [_, .integer high] := row.values | none
    guard (high >= 0 && LiteralData.boundedInteger high)
    return ⟨position, owner, some row.rowid, high⟩
  | _ => none

/-- Replace the sequence row in place or append the new row. The sequence
table itself uses ordinary rowids. -/
def SequenceEntry.store (entry : SequenceEntry) (high : Int) (rows : List Row) : List Row :=
  let values := [entry.owner, Value.integer high]
  match entry.slot with
  | none => rows ++ [{ rowid := LiteralData.nextRowid rows, values }]
  | some slot => rows.map fun row => if row.rowid == slot then { row with values } else row

/-- Check the complete internal write before storing it. It changes no
connection counters or RETURNING rows. -/
def KeyState.writeSequence (catalog : Catalog) (state : KeyState) (position : Nat)
    (rows : List Row) : Except KeyStop KeyState := do
  let some table := (state.database catalog).table position | throw .undescribed
  let next := { table with rows }
  if LiteralData.constraints (catalog.uniqueKeys position table.shape) next &&
      LiteralData.rowidsDistinct next && rows.all (LiteralData.rowAdmitted table.shape) &&
      catalog.outsideLinks position then
    return state.changeRows position fun _ => rows
  throw .undescribed

/-- Publish the mark only when the outer INSERT succeeded. An ignored
candidate can raise the mark. A FAIL stop bypasses this function. -/
def SequenceEntry.finish (entry : SequenceEntry) (catalog : Catalog) (state : KeyState) :
    Except KeyStop KeyState :=
  let high := state.mark.getD entry.original
  if entry.slot.isSome && high == entry.original then .ok state
  else state.writeSequence catalog entry.position (entry.store high (state.rows.getD entry.position []))

/-- A trigger or foreign key action can update a different table, including
one in another schema. Until index entries are tracked separately, exclude
such programs when a rewrite could leave a stale covering index. -/
def indirectRewriteRisk (database : Database) (frame : RowFrame) (images : Option (Schemas Database)) : Bool :=
  let risk := fun (db : Database) => db.catalog.zipIdx.any fun (_, pos) =>
    (db.table pos).any (LiteralData.riskyRewrite db.catalog pos)
  (frame.keys || !frame.programs.isEmpty) &&
    (risk database || images.any fun family =>
      risk family.main || risk family.temp || family.attached.any (fun item => risk item.value))

/-- Run a single-target statement with its private high water mark.
The optional family supplies other targets of trigger programs.
Model restrictions exclude noncanonical sequence entries, automatic inserts
that run triggers or occur inside triggers, and automatic inserts with DO UPDATE.
Trigger programs can introduce more targets and DO UPDATE can change
a live key independently of the candidate. -/
def automaticWork (database : Database) (frame : RowFrame) (work : RowWork)
    (run : KeyState → Except KeyStop KeyState) (images : Option (Schemas Database) := none) : Except KeyStop KeyState :=
  let start : KeyState := { rows := database.rows, slot := frame.slot, images }
  if indirectRewriteRisk database frame images || frame.programs.any (fun program => program.body.any fun
      | .insert position _ _ _ _ slot => ((start.target database.catalog slot).bind fun db => db.catalog.tableAt position).any (·.autoIncrement)
      | .update .. | .delete .. | .query .. | .raise .. => false) then .error .undescribed
  else match work with
    | .insert target _ _ clauses .. =>
      if (database.catalog.tableAt target).any (·.autoIncrement) then
        if !frame.programs.isEmpty || clauses.any (fun c => c.action matches .update ..) then .error .undescribed
        else match database.sequenceEntry target with
          | none => .error .undescribed
          | some entry => run { start with mark := some entry.original } >>= entry.finish database.catalog
      else run start
    | .update .. | .delete .. => run start

end Belay.Sqlite.Model
