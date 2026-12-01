import Belay.Sqlite.Queries.Automation.SqlSelectLeaf
import Belay.Sqlite.Queries.Automation.SqlSelectRules
import Belay.Sqlite.Schema.Rows.SqlSelectRules
import Lean.Meta.Tactic.Subst

set_option doc.verso true

namespace Belay.Sqlite.Select
open Lean Meta Elab Tactic

/-- The phases whose rules read a result of a query: the window, the order, {lit}`DISTINCT`, the
projection, {lit}`HAVING`, the aggregates, the groups, the compound operators and the subqueries. -/
def resultPhases : List SelectPhase :=
  [.window, .order, .distinct, .project, .having, .aggregate, .group, .compound, .subquery]

/-- The phases whose rules apply to a hypothesis of the given type:
- membership in the results of a query ({lit}`Resolved.Query.possibleResults`), and a result that
  the meaning of a query block permits ({lit}`Resolved.Query.meaningOn`): the
  {name}`resultPhases`;
- membership in the scanned rows of a table ({lit}`Database.scanAt`): the source phase;
- any other fact: the filter and expression phases.

A result that the meaning of a query over a database permits
({name}`Belay.Sqlite.Model.Resolved.Query.meaning`) gets no result phase: its rules need the source
rows of the database, which evaluation cannot give for a database variable. To use the rules,
rewrite the hypothesis with {name}`Belay.Sqlite.Model.Resolved.Query.meaning_iff` first. That law
needs two premises: no source of the query is a subquery, and
{name}`Belay.Sqlite.Model.Resolved.Query.source` gives the source
rows for the database. -/
def phasesOfFact (type : Expr) : List SelectPhase :=
  match type.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, collection, _]) =>
    match collection.getAppFn.constName? with
    | some ``Belay.Sqlite.Model.Resolved.Query.possibleResults => resultPhases
    | some ``Belay.Sqlite.Database.scanAt => [.source]
    | _ => [.filter, .expression]
  | (``Belay.Sqlite.Model.Resolved.Query.meaningOn, #[_, _, _, _]) => resultPhases
  | _ => [.filter, .expression]

/-- The fact of a hypothesis to which each forward rule applies at most once, so that a rule whose
fact has a new witness does not apply again: for a membership, the collection, which a
substitution of the member does not change; otherwise the type. The result of a hypothesis of
{lit}`Resolved.Query.meaningOn` stays a variable ({lit}`substituteVariables`), so its type, and
with it its fact, stays the same, and two results of one block are two facts. -/
def ruleFact (type : Expr) : Expr :=
  match type.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, collection, _]) => collection
  | _ => type

/-- The variables that are the result of a hypothesis of {lit}`Resolved.Query.meaningOn`. -/
def meaningResults (goal : MVarId) : MetaM (Array FVarId) := goal.withContext do
  (← getLCtx).foldlM (init := #[]) fun found declaration => do
    match (← instantiateMVars declaration.type).getAppFnArgs with
    | (``Belay.Sqlite.Model.Resolved.Query.meaningOn, #[_, _, _, .fvar result]) =>
      return found.push result
    | _ => return found

/-- Substitute each variable that a hypothesis equates to a term, as {lit}`substVars`, except the
result of a hypothesis of {lit}`Resolved.Query.meaningOn` ({name}`meaningResults`). A rule such as
{lit}`Resolved.Query.mem_meaningOn_ungrouped` gives an equation for the result; the equation stays
a hypothesis, and the hypothesis of the meaning keeps its type, so that each rule applies to it
once ({name}`ruleFact`). -/
partial def substituteVariables (goal : MVarId) : MetaM MVarId := goal.withContext do
  let kept ← meaningResults goal
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let some (_, left, right) := (← instantiateMVars declaration.type).eq? | continue
    for (side, symm) in [(left, false), (right, true)] do
      if side.isFVar && !kept.contains side.fvarId! then
        if let some (_, next) ← substCore? goal declaration.fvarId symm (tryToSkip := true) then
          return ← substituteVariables next
  return goal

/-- Whether a term reads the query model: a declaration of the resolved query
({lit}`Belay.Sqlite.Model.Resolved`), such as {lit}`Resolved.Query.results`, a phase function such as
{lit}`Resolved.filtered`, or the scanned rows of a table ({lit}`Database.scanAt`). -/
def readsQueryModel (term : Expr) : Bool :=
  (term.find? fun part => match part.constName? with
    | some name => (`Belay.Sqlite.Model.Resolved).isPrefixOf name || name == ``Belay.Sqlite.Database.scanAt
    | none => false).isSome

/-- Whether the goal is about a query: its target or one of its hypotheses reads the query model
({name}`readsQueryModel`). -/
def aboutQuery (goal : MVarId) : MetaM Bool := goal.withContext do
  if readsQueryModel (← instantiateMVars (← goal.getType)) then return true
  (← getLCtx).anyM fun declaration => do
    if declaration.isImplementationDetail then return false
    return readsQueryModel (← instantiateMVars declaration.type)

end Belay.Sqlite.Select
