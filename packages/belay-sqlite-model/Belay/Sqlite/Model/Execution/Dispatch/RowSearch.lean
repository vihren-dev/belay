module

public import Belay.Sqlite.Model.Execution.Dispatch.RowTransactions
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
public import Belay.Sqlite.Model.Execution.Dispatch.CorrelatedPoints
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

/-- A point can select at most one group. The other components stay
attached to the same successor even if the answer projects one column. -/
private def pointSearch (groups : List RowGroup) (s : SqliteSystem) (id : Int)
    (h : SqliteHandle) (plan : SchemaPlan) (params : List Value) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution) :
    Nat × Option RowSearch := Id.run do
  let some read := plan.pointRead? id h s groups | return (0, none)
  for g in groups, i in [:groups.length] do
    let some point := g.readKey id h read params | continue
    let some k := point | return (0, some (RowSearch.concrete (step s) (groups.map .permutation)))
    let (count, answers) := g.countProbes s k budget
    let some probes := answers | return (count, none)
    let results := probes.map fun (witness, pinned) =>
      let kept := ((groups.set i pinned).filter RowGroup.pending).map SqliteComponent.permutation
      RowSearch.concrete (step witness) kept
    if !(plan.statement matches .query ..) then
      for r in results do
        for (_, next) in r.replies do
          for component in next.components do
            let .permutation kept := component | return (count, none)
            if (kept.assignment.replaceWitness kept.assignment kept.locations next.system).isNone then
              return (count, none)
    return (count, some ⟨results.flatMap (·.replies), results.findSome? (·.gap),
      { probes := count, evaluations := probes.length }⟩)
  return (0, none)

/-- Run one request against all components. For example, two independent
free copies can retain both assignments until a point read selects one.
Use the budget to limit point expansion and whole-layout fallback. -/
def RowCandidate.search (c : RowCandidate) (id : Int) (key : Option Int) (context : ResolveContext)
    (clock : Option Clock) (index : Nat) (sql : Syntax.Statement) (params : List Value)
    (budget : Nat) : RowSearch := Id.run do
  let s := c.system
  let step := fun (sys : SqliteSystem) => match key with
    | some k => sys.preparedCoverage id k context clock index params true
    | none => sys.sessionCoverage id context clock index sql params true
  let some (h, p) := s.activeProgram id key context sql | return c.fallback budget step
  let plan := p.livePlan h
  let some groups := c.components.mapM (fun
      | .permutation g => some g
      | .alternatives _ => none) | return c.fallback budget step
  if groups.isEmpty || freeProjection plan then
    if let some (x, group) := s.delayCopy id h p context.profile clock index params then
      let keep := if group.pending then .permutation group :: c.components else c.components
      return ⟨[(x.output, ⟨x.next, keep⟩)], none, {}⟩
  if groups.isEmpty then return RowSearch.concrete (step s)
  let (count, found) := pointSearch groups s id h plan params budget step
  if let some result := found then return result
  let boundary := plan.statement matches .begin | .rollback | .commit
  let moving := boundary || groups.any fun g =>
    (g.restoreTarget id h plan).isSome || (g.dropTemp id h plan).isSome
  let independent := (plan.queryFootprint id h).avoids groups || groups.all (·.independent id h p)
  if moving || independent then
    let result := step s
    if moving then
      if let (.continued (.done n) next [], []) := result then
        if let some keep := transport groups s id h p plan ⟨.done n, next⟩ then
          return ⟨[(.done n, ⟨next, keep⟩)], none, { evaluations := 1 }⟩
    else
      let concrete := RowSearch.concrete result c.components
      if concrete.replies.all (fun (_, next) => groups.all fun g =>
          (g.assignment.replaceWitness g.assignment g.locations next.system).isSome) then
        return concrete
    let fallback := c.fallback budget step
    return { fallback with work := { fallback.work with evaluations := 1 + fallback.work.evaluations } }
  let fallback := c.fallback budget step
  return { fallback with work := { fallback.work with probes := count } }

end Belay.Sqlite.Model
