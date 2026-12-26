module

public import Belay.Sqlite.Model.Execution.Dispatch.RowReads
import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Catalog.Exec -- shake: keep

public section

set_option doc.verso true

/-! A scan of an unindexed copy into an empty rowid table can preserve
the same physical assignment. Check the program before running it and
the stored rows afterwards. -/

namespace Belay.Sqlite.Model

/-- The scan must deliver all columns once, in order, and cannot choose
another access path. A successful insertion into an empty ordinary table
must preserve the payload at each key. Refuse rules that could replace,
skip or modify a row. Check the resulting image separately with
{name}`RowAssignment.replaceWitness`. -/
def RowGroup.restoreTarget (g : RowGroup) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) : Option Identifier := do
  let .insertSelect pos cells query [] [] none [] rules := plan.statement | none
  guard (rules.all fun r => r.programs.isEmpty && !r.keys)
  let [{ source := .table operand, condition := none, .. }] := query.sources | none
  guard (!query.aggregate && query.compound.isNone && query.orderBy.isEmpty &&
    query.groupBy.isEmpty && query.filter.isNone && query.having.isNone &&
    query.limit.isNone && query.offset == 0 && query.limitParameter.isNone &&
    query.offsetParameter.isNone && query.distinct.isNone)
  let (_, source) ← (g.locations.filterMap (·.operand id h plan)).find? (·.1 == operand)
  let db ← h.session.state.database.get plan.slot
  let frame ← (scanFrame plan.inputs h.session.state.database db).toOption
  guard ((frame.catalog.accessKeys operand source).isEmpty)
  let table ← db.table pos
  let shape := table.shape
  guard (table.rows.isEmpty && !shape.withoutRowid && shape.rowidAlias.isNone &&
    !shape.autoIncrement && shape.columns.all (·.generated.isNone) &&
    (!h.session.foreignKeys || shape.allForeignKeys.isEmpty))
  let indexes := List.range shape.columns.length
  guard (source.columns.length == indexes.length &&
    query.columns == indexes.map (fun i => .scalar (.column i)) &&
    (cells == indexes.map .record || cells == indexes.map .source))
  guard ((g.assignment.witness.map Row.rowid) ==
    (List.range' 1 g.assignment.keys.length).map Int.ofNat)
  return (← db.catalog[pos]?).name

/-- Retain a shared assignment only if the restore completed and the
concrete successor contains the same rows at every source and destination.
This rejects affinity changes and any missing peer or file. -/
def RowGroup.restored (g : RowGroup) (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (slot : SchemaId) (name : Identifier) (execution : SystemExecution) : Option RowGroup := do
  guard (execution.output matches .done _)
  let locations := s.copyLocations id h slot name ++ g.locations
  guard (g.assignment.replaceWitness g.assignment locations execution.next).isSome
  return { g with locations }

/-- Remove only the dropped live table. A transaction can still hold its
rollback image, and a previous restore can keep the assignment alive.
This rule applies only to the connection's private TEMP slot. -/
def RowGroup.dropTemp (g : RowGroup) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) : Option RowGroup := do
  let .drop positions none := plan.statement | none
  guard (plan.slot == .temp)
  let removed := fun loc : RowLocation =>
    loc.image == .live id .temp &&
      (h.session.state.database.temp.catalog.findTable loc.name).any (positions.contains ·.1)
  guard (g.locations.any removed)
  return { g with locations := g.locations.filter (!removed ·) }

end Belay.Sqlite.Model
