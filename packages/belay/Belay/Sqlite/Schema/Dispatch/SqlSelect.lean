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

/-- The fact of a hypothesis, of the given declaration and type, to which each forward rule applies
at most once, so that a rule whose fact has a new witness does not apply again:
- for a membership, the collection, which a substitution of the member does not change;
- for a result that the meaning of a query block permits ({lit}`Resolved.Query.meaningOn`), in a
  hypothesis that the user names, the meaning without the result and the name of the hypothesis. A
  rule such as {lit}`Resolved.Query.mem_meaningOn_ungrouped` gives an equation that substitutes the
  result, which keeps the name, and two named results of one block are two facts. Two hypotheses
  with the same name share their fact, so a rule applies to only one of them;
- otherwise the type. -/
def ruleFact (declaration : LocalDecl) (type : Expr) : Expr :=
  match type.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, collection, _]) => collection
  | (``Belay.Sqlite.Model.Resolved.Query.meaningOn, #[_, _, _, _]) =>
    if declaration.userName.hasMacroScopes then type
    else .app type.appFn! (mkStrLit declaration.userName.toString)
  | _ => type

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
