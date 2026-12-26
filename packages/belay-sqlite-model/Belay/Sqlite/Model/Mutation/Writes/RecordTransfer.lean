module

public import Belay.Sqlite.Model.Mutation.Writes.TransferEligibility
public import Belay.Sqlite.Model.Query.Exec -- shake: keep

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Decide which input the INSERT consumes before enumerating orders.
A transfer scans stored records exactly once, in table order. -/
inductive RecordTransfer where
  /-- Evaluate the SELECT and apply target affinity. -/
  | ordinary
  /-- Read the original cells and keep source rowids when copying indexes. -/
  | copy (rows : List Row) (preserveIds : Bool)
  /-- The catalog lacks information needed to distinguish the two paths. -/
  | unknown

/-- Use the actual target contents for SQLite's runtime emptiness test.
A write program can exist for reasons other than an INSERT trigger, such
as maintaining a sequence. Check the event and the schema of the trigger. -/
def recordTransfer (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query)
    (algorithm : Option ConflictAlgorithm) (rules : Option Resolved.WriteRules)
    (database frame : Database) (table : Table) : RecordTransfer :=
  if !(cells.any (· matches .record _)) || query.emptyScan frame then .ordinary else Id.run do
  let [{ source := .table position, .. }] := query.sources | return .ordinary
  if position == target then return .ordinary
  let some source := frame.table position | return .unknown
  if rules.any (fun r => r.programs.any fun p =>
      p.targetSchema == r.slot && p.table == target && p.event == .insert) then return .ordinary
  let (eligibility, empty) := transferEligibility frame.catalog position source.shape
    database.catalog target table.shape algorithm (rules.any (·.keys))
  if empty && !table.rows.isEmpty then return .ordinary
  match eligibility with
  | .no => return .ordinary
  | .uncertain => return .unknown
  | .yes => return .copy source.scanRows (!table.shape.withoutRowid && table.shape.rowidAlias.isNone &&
      !(database.catalog.accessKeys target table.shape).isEmpty)

namespace RecordTransfer

/-- On fallback, restore ordinary assignment even for a syntactic star.
Keep omitted cells and their defaults unchanged. -/
def cells (plan : RecordTransfer) (input : List Resolved.SourceCell) : List Resolved.SourceCell :=
  match plan with
  | .copy .. => input
  | .ordinary | .unknown => input.map fun
    | .record i => .source i
    | .source i => .source i
    | .cell c => .cell c

/-- The selected producer supplies one raw scan or all query productions. -/
def productions (plan : RecordTransfer) (query : Resolved.Query)
    (context : Resolved.EvalContext) (frame : Database) (streaming : Bool) : Option (List SourceProduction) :=
  match plan with
  | .ordinary => query.productions context frame streaming
  | .unknown => none
  | .copy rows _ => some [⟨rows.map Row.values, none⟩]

/-- Only ordinary evaluation can have partial coverage of several orders.
A failed transfer never yields a witness from the fallback path. -/
def isOrdinary : RecordTransfer → Bool
  | .ordinary => true
  | .copy .. | .unknown => false

/-- When copying a secondary index, the hidden rowids form part of its key. -/
def rowids : RecordTransfer → Option (List Int)
  | .copy rows true => some (rows.map Row.rowid)
  | .copy _ false | .ordinary | .unknown => none

end RecordTransfer
end Belay.Sqlite.Model
