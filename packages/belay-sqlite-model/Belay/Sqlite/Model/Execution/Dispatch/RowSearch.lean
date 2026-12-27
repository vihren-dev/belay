module

import Belay.Sqlite.Model.Mutation.Exec
public import Belay.Sqlite.Model.Execution.Dispatch.RowTransactions
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
public import Belay.Sqlite.Model.Execution.Dispatch.CorrelatedPoints
public import Belay.Sqlite.Model.Execution.Dispatch.FiniteTransfer
public import Belay.Sqlite.Model.Execution.Dispatch.WriteFootprint
import Belay.Sqlite.Model.Bags.Exec
import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Dispatch one SQL request on a concrete system or a delayed copy.
An unsupported symbolic operation retains concrete witnesses with a gap. -/

namespace Belay.Sqlite.Model

/-- A concrete witness for the whole history and, when possible, independent
components describing additional compatible histories. -/
structure RowCandidate where
  /-- All live and saved copies contain the current witness. -/
  system : SqliteSystem
  /-- The empty product denotes just the concrete system. -/
  components : List SqliteComponent := []

/-- Count dispatch work independently of the number of replies. For
example, one evaluator call can yield six successors. Use the defaults
for a free copy that bypasses ordinary session evaluation. -/
structure RowSearchWork where
  /-- Distinct answers submitted for probing after the budget check. -/
  probes : Nat := 0
  /-- Attempts to resolve a whole group, including budget refusals. -/
  resolutions : Nat := 0
  /-- Ordinary step calls, including failed transfers. -/
  evaluations : Nat := 0

/-- Collect the witnessed outputs and successor candidates of one SQL request.
Keep any restriction alongside them so partial coverage remains visible. -/
structure RowSearch where
  /-- Each output belongs to the candidate paired with it. -/
  replies : List (Output × RowCandidate)
  /-- Missing alternatives prevent exhaustive exclusion. -/
  gap : Option String := none
  /-- Dispatch counters for this request. Ignore them for membership checks. -/
  work : RowSearchWork := {}

/-- Test whether a resolved table in the current slot carries any live
assignment. The name lookup uses the pre-DDL catalog. -/
def RowGroup.owns (g : RowGroup) (id : Int) (slot : SchemaId) (db : Database)
    (position : Nat) : Bool :=
  g.locations.any fun loc => loc.image == .live id slot &&
    (db.catalog.findTable loc.name).any (·.1 == position)

/-- Preserve assignments through operations whose effects do not depend
on the group's physical order. A MAIN rename may take the TEMP lock to
rewrite trigger definitions. An update of an empty table with a row-local filter
evaluates no assignment, including scalar subqueries in SET. -/
def RowGroup.independent (g : RowGroup) (id : Int) (h : SqliteHandle) (p : PreparedSql) : Bool :=
  let slot := p.plan.slot
  let db := h.session.state.database.get slot
  let privateOnly := g.locations.all fun loc =>
    loc.image == .live id .temp || loc.image == .saved id .temp
  match p.plan.statement with
  | .setting .. | .createTable .. | .createView .. | .createTrigger .. => true
  | .createIndex _ _ ix => db.any fun d => !g.owns id slot d ix.table
  | .addColumn pos .. => db.any fun d => !g.owns id slot d pos
  | .drop positions none => (privateOnly && slot == .main) || db.any fun d => positions.all fun pos =>
      d.catalog[pos]?.any fun obj => (obj.entry matches .index _)
  | .update pos _ filter [] _ rules => db.any fun d =>
      (d.table pos).any (·.rows.isEmpty) && rules.all (·.programs.isEmpty) &&
      filter.all fun e => !e.readsClock && !e.any Resolved.Expr.isFallibleCall &&
        !e.any Resolved.Expr.namesSubquery
  | .begin | .commit | .rollback => false
  | .drop .. | .rewrite .. | .dropColumn .. | .insert .. | .update .. | .upsert .. | .delete ..
  | .createTableAs .. | .insertSelect .. | .prepareError .. | .query .. =>
      privateOnly && slot == .main &&
      (p.wanted.temp == .unlocked || (p.plan.statement matches .rewrite ..))

/-- Keep each concrete successor with all components that survive this
call. Use the empty list when no row order remains unresolved. -/
def RowSearch.concrete (result : SystemStep × List SystemExecution)
    (components : List SqliteComponent := []) (missing : Option String := none) : RowSearch :=
  let (steps, gap) := match result.1 with
    | .ended reason => (result.2, some reason)
    | .continued .. => (result.1.executions, missing)
  ⟨steps.map (fun x => (x.output, ⟨x.next, components⟩)), gap, { evaluations := 1 }⟩

/-- Only choices with at least two unassigned slots and a surviving
location can affect a future observation. A single residual occurrence
already has its physical location in the witness. -/
def RowGroup.pending (g : RowGroup) : Bool :=
  !g.locations.isEmpty && g.assignment.pool.length > 1

/-- Expand the entire product for a call without a specific rule.
On refusal, retain the checked witness with a coverage gap. -/
def RowCandidate.fallback (c : RowCandidate) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution) : RowSearch := Id.run do
  if c.components.isEmpty then return RowSearch.concrete (step c.system)
  let work : RowSearchWork := { resolutions := c.components.length, evaluations := 1 }
  if let some witnesses := LayoutAssignment.expand c.components c.system budget then
    let results := witnesses.map fun sys => RowSearch.concrete (step sys)
    return ⟨results.flatMap (·.replies), results.findSome? (·.gap),
      { work with evaluations := results.length }⟩
  let sample := RowSearch.concrete (step c.system) []
    (some s!"Delayed row layouts exceed budget {budget} or have stale images. Increase the budget or check the table locations.")
  return { sample with work }

/-- Retry an unsuccessful frame transfer with a separately reserved
layout allowance. Without that allowance, keep the already evaluated
witness and signal the missing alternatives. -/
private def RowCandidate.retry (c : RowCandidate) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution)
    (result : SystemStep × List SystemExecution) : RowSearch :=
  if budget = 0 then RowSearch.concrete result []
    (some "No layout allowance remains after the transfer. Increase the branch limit.")
  else
    let fallback := c.fallback budget step
    { fallback with work := { fallback.work with evaluations := 1 + fallback.work.evaluations } }

/-- A simple full-column projection reads the bag of one ordinary
table. Its free delivery order is independent of every earlier layout.
Leave expressions, subqueries and rowid access to concrete expansion. -/
private def freeProjection (plan : SchemaPlan) : Bool := Id.run do
  let .createTableAs _ _ _ _ q [] := plan.statement | return false
  let [{ source := .table _, condition := none, .. }] := q.sources | return false
  return q.filter.isNone && q.having.isNone && q.groupBy.isEmpty &&
    q.columns.all (· matches .scalar (.column _))

/-- Determine each group's new locations from one successful ordinary
transition. A group that cannot follow it forces whole-system expansion. -/
private def transport (groups : List RowGroup) (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (p : PreparedSql) (plan : SchemaPlan) (execution : SystemExecution) :
    Option (List SqliteComponent) := do
  let moved ← groups.mapM fun g => do
    match plan.statement with
    | .begin | .rollback | .commit => g.transaction s id h plan.statement execution.next
    | .setting .. | .createTable .. | .createView .. | .createTrigger .. | .createIndex ..
    | .addColumn .. | .drop .. | .rewrite .. | .dropColumn .. | .insert .. | .update ..
    | .upsert .. | .delete .. | .createTableAs .. | .insertSelect .. | .prepareError .. | .query .. =>
      if let some name := g.restoreTarget id h plan then
        g.restored s id h plan.slot name execution
      else if let some kept := g.dropTemp id h plan then pure kept
      else if g.independent id h p then pure g
      else none
  let keep := moved.filter RowGroup.pending
  guard (keep.all fun g =>
    (g.assignment.replaceWitness g.assignment g.locations execution.next).isSome)
  return keep.map .permutation

/-- Locate the first classified read and retain its original index.
A missing key on a classified read means the answer is independent
of the assignment. An unclassified group leaves the search open. -/
private def firstPoint (id : Int) (h : SqliteHandle) (read : SchemaPlan)
    (params : List Value) (i : Nat) : List RowGroup → Option (Nat × RowGroup × Option Nat)
  | [] => none
  | g :: gs =>
    match g.readKey id h read params with
    | some point => some (i, g, point)
    | none => firstPoint id h read params (i + 1) gs

/-- A point can select at most one group. The other components stay
attached to the same successor even if the answer projects one column. -/
private def pointSearch (groups : List RowGroup) (s : SqliteSystem) (id : Int)
    (h : SqliteHandle) (plan : SchemaPlan) (params : List Value) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution) :
    Nat × Option RowSearch := Id.run do
  let some read := plan.pointRead? id h s groups | return (0, none)
  let some (i, g, point) := firstPoint id h read params 0 groups | return (0, none)
  let some k := point | return (0, some (RowSearch.concrete (step s) (groups.map .permutation)))
  let (count, answers) := g.countProbes s k budget
  let some probes := answers | return (count, none)
  let results := probes.map fun (witness, pinned) =>
    let kept := ((groups.set i pinned).filter RowGroup.pending).map SqliteComponent.permutation
    RowSearch.concrete (step witness) kept
  let restricted := fun (_ : Unit) =>
    let samples := results.flatMap fun r => r.replies.map fun (out, c) => (out, RowCandidate.mk c.system [])
    some (RowSearch.mk samples
      (some "A point update invalidated a retained layout. Retry with concrete inputs.")
      { probes := count, evaluations := probes.length })
  if !(plan.statement matches .query ..) then
    for r in results do
      for (_, next) in r.replies do
        for component in next.components do
          let .permutation kept := component | return (count, restricted ())
          if (kept.assignment.replaceWitness kept.assignment kept.locations next.system).isNone then
            return (count, restricted ())
  return (count, some ⟨results.flatMap (·.replies), results.findSome? (·.gap),
    { probes := count, evaluations := probes.length }⟩)

/-- Retain independent finite alternatives across a plain insert or a
catalog edit on a single idle connection. A rename follows the original
catalog positions. Any dependency or nonlocal effect must fall back. -/
private def finiteStep (c : RowCandidate) (id : Int) (h : SqliteHandle) (plan : SchemaPlan)
    (budget : Nat) (step : SqliteSystem → SystemStep × List SystemExecution) : Option RowSearch := do
  let [(owner, _)] := c.system.handles | none
  guard (owner == id && h.statements.isEmpty && h.session.state.snapshot.isNone &&
    h.access == .unlocked && plan.slot == .main && !plan.checkAll)
  let held := (← c.components.mapM SqliteComponent.finiteLocations).flatten
  let db := h.session.state.database.main
  guard (held.all fun loc => match loc.image with
    | .live who slot => who == id && slot == .main
    | .file path => h.file == some path
    | .saved .. => false)
  let (target, renamed) ← match plan.statement with
    | .insertSelect .. => do
      let touched ← plan.independentInsert id h c.system held
      some (some touched, none)
    | .createTable .. => some (none, none)
    | .drop positions none => do
      guard (held.all fun loc => (db.catalog.findTable loc.name).any fun t =>
        !positions.contains t.1)
      some (none, none)
    | .rewrite catalog => some (none, some catalog)
    | .begin | .rollback | .commit | .setting .. | .createView .. | .createTrigger ..
    | .createIndex .. | .addColumn .. | .drop .. | .dropColumn .. | .insert ..
    | .update .. | .upsert .. | .delete .. | .createTableAs .. | .prepareError ..
    | .query .. => none
  let result := step c.system
  let grouped : Option RowSearch := do
    let (.continued (.done n) next rest, []) := result | none
    let keep ← c.components.mapM (SqliteComponent.moveFinite c.system next db.catalog renamed)
    let added ← match target with
      | none => if rest.isEmpty then some [] else none
      | some locations => SystemExecution.groupLayouts ⟨.done n, next⟩ rest locations
    return ⟨[(.done n, ⟨next, added ++ keep⟩)], none, { evaluations := 1 }⟩
  if let some found := grouped then return found
  if c.components.isEmpty then return RowSearch.concrete result
  return c.retry budget step result

/-- A read of unrelated tables retains the same product. Check every
successor before retaining the layouts. Charge the attempted call even
when a stale image forces ordinary enumeration. -/
def RowCandidate.carryRead (c : RowCandidate) (groups : List RowGroup)
    (budget : Nat) (step : SqliteSystem → SystemStep × List SystemExecution) : RowSearch :=
  let result := step c.system
  let concrete := RowSearch.concrete result c.components
  if concrete.replies.all (fun (_, next) => groups.all fun g =>
      (g.assignment.replaceWitness g.assignment g.locations next.system).isSome) then
    concrete
  else c.retry budget step result

/-- Run one request against all components. For example, two independent
free copies can retain both assignments until a point read selects one.
The layout budget also limits point expansion unless the caller supplies
a separate probe budget. A speculative transfer can use one extra call. -/
def RowCandidate.search (c : RowCandidate) (id : Int) (key : Option Int) (context : ResolveContext)
    (clock : Option Clock) (index : Nat) (sql : Syntax.Statement) (params : List Value)
    (budget : Nat) (probeBudget : Nat := budget) : RowSearch := Id.run do
  let s := c.system
  let step := fun (sys : SqliteSystem) => sys.recordedCall id key context clock index sql params
  let some (h, p) := s.activeProgram id key context sql | return c.fallback budget step
  let plan := p.livePlan h
  if (plan.statement matches .insertSelect ..) || c.components.any (· matches .alternatives _) then
    if let some result := finiteStep c id h plan budget step then return result
  let some groups := c.components.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) | return c.fallback budget step
  if groups.isEmpty || freeProjection plan then
    if let some (x, group) := s.delayCopy id h p context.profile clock index params then
      let keep := if group.pending then .permutation group :: c.components else c.components
      return ⟨[(x.output, ⟨x.next, keep⟩)], none, {}⟩
  if groups.isEmpty then return RowSearch.concrete (step s)
  if (plan.queryFootprint id h).avoids groups then return c.carryRead groups budget step
  let (count, found) := pointSearch groups s id h plan params probeBudget step
  if let some result := found then return result
  if count != 0 then
    let fallback := c.fallback budget step
    return { fallback with work := { fallback.work with probes := count } }
  let boundary := plan.statement matches .begin | .rollback | .commit
  let moving := boundary || groups.any fun g =>
    (g.restoreTarget id h plan).isSome || (g.dropTemp id h plan).isSome
  let independent := groups.all (·.independent id h p) &&
    plan.statement.indirectLocal (h.session.state.database.map Database.catalog) plan.slot
  if !moving && (independent || (plan.writeFootprint id h s).clears groups) then
    return c.carryRead groups budget step
  if moving then
    let result := step s
    if let (.continued (.done n) next [], []) := result then
      if let some keep := transport groups s id h p plan ⟨.done n, next⟩ then
        return ⟨[(.done n, ⟨next, keep⟩)], none, { evaluations := 1 }⟩
    return c.retry budget step result
  return c.fallback budget step

end Belay.Sqlite.Model
