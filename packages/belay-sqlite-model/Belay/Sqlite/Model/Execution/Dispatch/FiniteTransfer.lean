module

public import Belay.Sqlite.Model.Execution.Dispatch.SharedLayouts
public import Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Catalog.Exec

public section

set_option doc.verso true

/-! A finite materialization stores whole target layouts produced by the
ordinary evaluator. A later plan may use that representation only when
it preserves the independent choices of all earlier targets. -/

namespace Belay.Sqlite.Model

/-- A new alternative must reconstruct the actual successor from the
chosen witness by replacing only the declared tables. Both successors
come from the same statement, so they share the connection clock. -/
def LayoutAssignment.between (locations : List RowLocation) (base other : SqliteSystem) :
    Option LayoutAssignment := do
  let changes ← locations.mapM fun loc => do
    let before ← loc.read base
    let after ← loc.read other
    return LayoutChange.mk loc before after
  let rebuilt ← LayoutAssignment.rebuild changes base
  guard (rebuilt.sameContext other)
  return changes

/-- Group a successful nonempty list of ordinary executions sharing a
reply. Each full patch includes all affected images, including the file.
For example, two distinct orders of a text primary key can yield two
rowid layouts despite identical INSERT counters. -/
def SystemExecution.groupLayouts (x : SystemExecution) (rest : List SystemExecution)
    (locations : List RowLocation) : Option (List SqliteComponent) := do
  guard (!locations.isEmpty)
  let choices ← (x :: rest).mapM fun y => do
    guard (x.output == y.output)
    LayoutAssignment.between locations x.next y.next
  match choices.eraseDups with
  | [] => none
  | [_] => return []
  | first :: second :: more => return [.alternatives (first :: second :: more)]

namespace SqliteComponent

/-- Locate a finite component by the common address list of its choices.
The dispatcher constructs these with {name}`SystemExecution.groupLayouts`. -/
def finiteLocations : SqliteComponent → Option (List RowLocation)
  | .alternatives (first :: _) => some (first.map LayoutChange.location)
  | .alternatives [] | .permutation _ => none

/-- Keep each alternative together through a catalog edit. The original
position determines its new name on a rewrite. A missing table, stale
witness or change to a reserved table calls for ordinary evaluation. -/
def moveFinite (before after : SqliteSystem) (original : Catalog) (renamed : Option Catalog)
    (c : SqliteComponent) : Option SqliteComponent := do
  let .alternatives choices := c | none
  let next ← choices.mapM fun patch => patch.mapM fun x => do
    guard (!reservedName x.location.name && x.location.read before == some x.before)
    let name ← match renamed with
      | none => some x.location.name
      | some catalog => do
        let (pos, _) ← original.findTable x.location.name
        some (← catalog[pos]?).name
    let loc := { x.location with name }
    guard (!reservedName name && loc.read after == some x.before)
    return { x with location := loc }
  return .alternatives next

end SqliteComponent

/-- Target images for a new independent INSERT SELECT. Exclude programs
that can read an earlier target, including implicit trigger or key work.
Limit the source to a simple column projection of a single base table. -/
def SchemaPlan.independentInsert (p : SchemaPlan) (id : Int) (h : SqliteHandle)
    (s : SqliteSystem) (held : List RowLocation) : Option (List RowLocation) := do
  let .insertSelect pos cells query [] [] none [] rules := p.statement | none
  guard (rules.all (fun r => r.programs.isEmpty && !r.keys))
  guard (cells.all (· matches .source _ | .record _ | .cell (.value _)))
  let [⟨.inner, .table src, none⟩] := query.sources | none
  guard (query.scansRows && query.filter.isNone && query.having.isNone &&
    query.columns.all (· matches .scalar (.column _)))
  let input ← p.scanLocation id h src
  let target ← p.scanLocation id h pos
  guard (target.image == .live id .main && !reservedName target.name)
  let locations := s.copyLocations id h .main target.name
  guard (held.all fun loc => (input :: locations).all fun touched =>
    decide (loc.address ≠ touched.address))
  return locations

end Belay.Sqlite.Model
