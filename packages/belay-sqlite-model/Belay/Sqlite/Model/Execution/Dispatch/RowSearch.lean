module

public import Belay.Sqlite.Model.Execution.Dispatch.RowTransactions
import Belay.Sqlite.Model.Bags.Exec
import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Dispatch one SQL request on a concrete system or a delayed copy.
An unsupported symbolic operation retains concrete witnesses with a gap. -/

namespace Belay.Sqlite.Model

/-- A concrete witness for the whole history and, when possible, one
group describing additional compatible histories. -/
structure RowCandidate where
  /-- All live and saved copies contain the group's current witness. -/
  system : SqliteSystem
  /-- An absent group denotes just the concrete system. -/
  group : Option RowGroup := none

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

/-- Keep the concrete successors and any restriction. A caller that
cannot transport the group supplies a reason for losing its alternatives. -/
def RowSearch.concrete (result : SystemStep × List SystemExecution)
    (group : Option RowGroup := none) (missing : Option String := none) : RowSearch :=
  let (steps, gap) := match result.1 with
    | .ended reason => (result.2, some reason)
    | .continued .. => (result.1.executions, missing)
  ⟨steps.map (fun x => (x.output, ⟨x.next, group⟩)), gap, { evaluations := 1 }⟩

/-- Preserve sharing across a successful restore, DROP or transaction boundary. Refuse an
unexpected branch count or error so the caller can fall back. The first
result counts step calls even on refusal. -/
def RowGroup.transfer (g : RowGroup) (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (step : Unit → SystemStep × List SystemExecution) :
    Nat × Option RowSearch := Id.run do
  let target := g.restoreTarget id h plan
  let drop := g.dropTemp id h plan
  let boundary := plan.statement matches .begin | .rollback | .commit
  unless target.isSome || drop.isSome || boundary do return (0, none)
  let (.continued (.done n) next [], []) := step () | return (1, none)
  let some group := (match target with
    | some name => g.restored s id h plan.slot name ⟨.done n, next⟩
    | none => if boundary then g.transaction s id h plan.statement next else drop)
    | return (1, none)
  let keep := if group.locations.isEmpty then none else some group
  return (1, some ⟨[(.done n, ⟨next, keep⟩)], none, { evaluations := 1 }⟩)

/-- Use ordinary evaluation on all residual layouts if the number of
permutations fits the budget. Repeated payloads do not create extra
systems. On exhaustion, the existing witness still supplies evidence. -/
def RowGroup.fallback (g : RowGroup) (s : SqliteSystem) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution) : RowSearch := Id.run do
  let size := g.assignment.pool.length
  if Resolved.selectionUnits budget size size > 0 then
    let layouts := (Bags.permutationsOf g.assignment.pool).eraseDups
    let systems := layouts.mapM fun values =>
      g.assignment.replaceWitness { g.assignment with pool := values } g.locations s
    if let some witnesses := systems then
      let results := witnesses.map fun sys => RowSearch.concrete (step sys)
      return ⟨results.flatMap (·.replies), results.findSome? (·.gap),
        { resolutions := 1, evaluations := results.length }⟩
  let sample := RowSearch.concrete (step s) none
    (some s!"Delayed copy with {size} free rows exceeds budget {budget} or has stale images. Increase the budget or check the table locations.")
  return { sample with work := { resolutions := 1, evaluations := 1 } }

/-- Run one SQL statement across a {name}`RowCandidate`. Try a free copy before listing concrete
orders. For a point read, evaluate one ordinary request per distinct
payload to obtain the possible outputs. The budget limits this expansion
independently of the number of matching histories retained afterwards. -/
def RowCandidate.search (c : RowCandidate) (id : Int) (key : Option Int) (context : ResolveContext)
    (clock : Option Clock) (index : Nat) (sql : Syntax.Statement) (params : List Value)
    (budget : Nat) : RowSearch := Id.run do
  let s := c.system
  let step := fun (sys : SqliteSystem) => match key with
    | some k => sys.preparedCoverage id k context clock index params true
    | none => sys.sessionCoverage id context clock index sql params true
  let some g := c.group.filter (fun x => x.assignment.pool.length > 1) | do
    if let some (h, p) := s.activeProgram id key context sql then
      if let some (x, group) := s.delayCopy id h p context.profile clock index params then
        let keep := if group.assignment.pool.length > 1 then some group else none
        return ⟨[(x.output, ⟨x.next, keep⟩)], none, {}⟩
    return RowSearch.concrete (step s)
  let some (h, p) := s.activeProgram id key context sql | return g.fallback s budget step
  let plan := p.livePlan h
  if let some point := g.readKey id h plan params then
    let some k := point | return RowSearch.concrete (step s) (some g)
    match g.countProbes s k budget with
    | (probes, none) =>
      let result := g.fallback s budget step
      return { result with work := { result.work with probes } }
    | (count, some probes) =>
      let results := probes.map fun (witness, pinned) => RowSearch.concrete (step witness) (some pinned)
      return ⟨results.flatMap (·.replies), results.findSome? (·.gap),
        { probes := count, evaluations := probes.length }⟩
  let (calls, moved) := g.transfer s id h plan (fun _ => step s)
  if let some result := moved then return result
  let mut prior := calls
  if g.independent id h p then
    let result := RowSearch.concrete (step s) (some g)
    if result.replies.all (fun (_, next) =>
        (g.assignment.replaceWitness g.assignment g.locations next.system).isSome) then
      return { result with work := { evaluations := prior + 1 } }
    prior := prior + 1
  let result := g.fallback s budget step
  return { result with work := { result.work with evaluations := prior + result.work.evaluations } }

end Belay.Sqlite.Model
