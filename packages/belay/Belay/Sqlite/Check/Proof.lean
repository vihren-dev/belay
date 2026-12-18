import Belay.Sqlite.Check.Budget
import Belay.Sqlite.Check.Screen
import Belay.Sqlite.Check.ReplaySchema
import Belay.Sqlite.Tactics.Auto

set_option doc.verso true

/-! Checked proof automation with short closing tactics. The search of {lit}`sql_auto` is in
{lit}`Belay.Sqlite.Tactics.Auto`. The tactic's claim of
success is insufficient: the resulting term must prove the original proposition in the kernel
and pass the same dependency exclusions as counterexamples. -/

namespace Belay.Sqlite.Check

open Lean Meta Elab Term Tactic

/-- The hints of the default search: the resolution of a statement and the model coverage of a statement hold
by evaluation on a concrete database. A claim that needs other facts has no default proof, and the user proves
it with the explicit tactics and the hints that it needs. -/
def defaultSearchHints : TermElabM (Array (TSyntax `term)) :=
  return #[← `(rfl), ← `(⟨_, _, _, rfl⟩)]

/-- Definitions from these module roots give library propositions their structure.
Keep their heads visible so the query and program routes can recognize them. -/
private def libraryModuleRoots : List Name := [`Init, `Lean, `Std, `Belay]

/-- The tactic that opens a claim to the form of the search: a fresh triple with the assertion {lit}`ifOk`
becomes its check of the program at the initial context. First unfold names of claims from the user's
modules so that the binders are visible. A printed proof can also start from an expanded
claim in a module where the original name is unavailable. Every variable is introduced, and an equation that a
premise gives for a variable replaces the variable. -/
def openingTactic (proposition : Expr) : TermElabM (TSyntax `tactic) := do
  let environment ← getEnv
  let mut claim := proposition.consumeMData
  let mut names := #[]
  while let some name := claim.getAppFn.constName? do
    let some (.defnInfo _) := environment.find? name | break
    if (environment.getModuleIdxFor? name).any fun index =>
        libraryModuleRoots.contains (environment.header.moduleNames[index.toNat]!).getRoot then break
    let some body ← unfoldDefinition? claim | break
    names := names.push (mkIdent name)
    claim := body.consumeMData
  let openGoal ← `(tactic| ((first | refine (FreshEnsures.ifOkWith_iff _ _ _).2 ?_ | skip); intros; try subst_vars))
  if names.isEmpty then return openGoal
  return ← `(tactic| ((first | unfold $names:ident* | skip); $openGoal:tactic))

/-- A proposed proof term and tactic script. The checking operations certify the term and
independently elaborate the script against the original proposition. Constructing this record
alone establishes neither claim; use {name}`certify` for a term without a tactic suggestion. -/
structure Proven where
  /-- The proposed term, certified against the original proposition before acceptance. -/
  proof : Expr
  /-- The proposed script, independently checked before a successful editor suggestion. -/
  tactic : Syntax

/-- Remove quotation scopes before printing a suggested script. The returned syntax is an
untrusted text proposal: callers must parse it and certify its proof against the original goal. -/
def printableScript (script : Syntax) : Syntax :=
  script.rewriteBottomUp fun node =>
    if node.isIdent then mkIdentFrom node node.getId.eraseMacroScopes else node

/-- Run caller-selected proof automation on the exact proposition, without error-to-sorry
recovery. An error diagnostic, unsolved goal or forbidden dependency rejects the attempt. Use this primitive
to supply richer automation without changing the candidate search or certification rules. -/
def proveWith (proposition : Expr) (tactic : Syntax) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Proven := withoutErrToSorry do
  let priorErrors := (← getThe Core.State).messages.reportedPlusUnreported.toList.filter (·.severity == .error) |>.length
  let goal ← mkFreshExprMVar proposition
  let remaining ← Tactic.run goal.mvarId! (evalTactic tactic)
  let errors := (← getThe Core.State).messages.reportedPlusUnreported.toList.filter (·.severity == .error) |>.length
  if errors > priorErrors then throwError "SQL proof search emitted an error"
  unless remaining.isEmpty do throwError "SQL proof search left unresolved goals"
  let proof ← certify proposition (← instantiateMVars goal) excluded excludedLocals
  return { proof, tactic }

/-- Try logical, SQL simp-set and kernel-decision primitives, and the equivalence of a
program with itself ({name}`Sql.Equiv.refl`). Profile equality first compares its arguments
by congruence, so reflexivity does not execute different SQL programs. A run observation
({name}`Run.returnsResult`, {name}`Run.returnsError`, for example {lit}`Empty q db`) is a
conjunction at default transparency, so {lit}`trivial` would split it and execute the run of a
database variable; for profiles and run observations it unfolds only reducible definitions and
leaves execution to {lit}`decide +kernel`. This is a bounded attempt. Failed automation supplies no
evidence for the proposition. -/
def tryProof (proposition : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM (Option Proven) := do
  let (profile, observation) ← forallTelescopeReducing proposition fun _ conclusion => do
    let reducible ← whnfR conclusion
    let conclusion ← withTransparency .default <| whnf conclusion
    pure (conclusion.eq?.any fun (_, left, _) => left.isAppOf ``observationProfile,
      reducible.isAppOf ``Run.returnsResult || reducible.isAppOf ``Run.returnsError)
  let reflexivity ← if profile then `(tactic| (change _ = _; congr; done)) else `(tactic| rfl)
  let triviality ← if profile || observation then `(tactic| with_reducible trivial) else `(tactic| trivial)
  let tactic ← `(tactic| (intros; first
    | $reflexivity:tactic
    | $triviality:tactic
    | (simp [sql_simp]; done)
    | decide +kernel
    | exact Sql.Equiv.refl _))
  attempt (proveWith proposition tactic excluded excludedLocals)

/-! The databases that the compiled tests of a claim cannot decide. A query whose result the model
permits in more than one way gives an output {name}`Belay.Sqlite.Model.Output.permitted`, and the
compiled tests of programs can be undecided at such an output
({name}`Belay.Sqlite.Check.TestOutcome.undecided`). The search does not certify a database at
which the claim is undecided, and records why. -/

open Lean Meta Elab Term

/-- The two flags of a screen: whether the outcome fails, and whether it is undecided. -/
def TestOutcome.flags (outcome : TestOutcome) : Bool × Bool :=
  (outcome == .fails, outcome == .undecided)

/-- The compiled screens of a claim, from one compilation of its outcome ({name}`screenTerm`):
for a database and a value, the flags of the outcome ({name}`TestOutcome.flags`). The first flag
is true when the outcome fails: the database satisfies the premises of the claim and falsifies
its conclusion. The second flag is true when the outcome is undecided: the tests cannot decide a
premise or the conclusion there, because a run reaches a permitted output, and no premise fails.
It throws when the claim has no screen. -/
def compileScreens (proposition environment : Expr) (named : Array (Name × Expr)) :
    TermElabM (Database → Value → Bool × Bool) := do
  let outcome ← screenTerm proposition environment named
  let database := Lean.mkConst ``Database
  let value := Lean.mkConst ``Value
  let term ← withLocalDeclD `database database fun row => withLocalDeclD `value value fun cell =>
    do mkLambdaFVars #[row, cell] (mkApp (Lean.mkConst ``TestOutcome.flags)
      (mkApp2 outcome row cell).headBeta)
  checkCompiledClosure term
  let pair ← mkAppM ``Prod #[Lean.mkConst ``Bool, Lean.mkConst ``Bool]
  let type ← mkArrow database (← mkArrow value pair)
  compileTerm (Database → Value → Bool × Bool) type term

/-- The reason of a search that met a database it cannot decide: what failed, the database as SQL
when it has a SQL spelling, and what the user can do next. -/
def undecidedReason (database : Database) : String :=
  let shown := match Replay.databaseSql database with
    | some "" => " on the empty database"
    | some text => s!" on the database `{text}`"
    | none => ""
  s!"the check cannot decide the claim{shown}: a run of the claim reaches a query step whose \
    permitted results the check cannot list, for example group_concat over rows in any order, \
    and the search decides only queries that list their results. Prove the claim with \
    sql_run or sql_select, or supply a counterexample with (db := ...)"

/-! The default proof attempt of the SQL checker: a derived-column law for a claim with a schema premise, the short closing tactics of {name}`Belay.Sqlite.Check.tryProof`, then the
search of {lit}`sql_auto` on the check of a program or on a claim about the results of a run of a query
({name}`Belay.Sqlite.Select.isQueryRun`). The search needs the checks of a program in the form
that {lit}`sql_run` reads, so the attempt first opens a fresh triple to that form. The result is a script of
explicit steps: the checker elaborates it again without a search, and the kernel checks its proof against the
original claim. -/

open Lean Meta Elab Term Tactic Belay.Sqlite.Run

/-- Search for a proof of a claim that opens to the check of a program or to a claim about the run of a query,
with the routes of {lit}`sql_auto`,
using at most {name}`searchShare` of the budget that is left. Within that share a route that
exhausted its first allocation can use the work other routes left unused. The script of the result holds the opening and the explicit steps of the winning route, so it
proves the claim again without a search. None when the claim has no such proof. -/
def searchedProof (proposition : Expr) : TermElabM (Option Proven) := do
  let hints ← defaultSearchHints
  let share := searchShare.units (← remainingUnits)
  let found ← withinBudget share <| attempt do
    let opening ← openingTactic proposition
    let goal ← mkFreshExprMVar proposition
    let [opened] ← runStrict goal.mvarId! opening | throwError "the claim has no single goal after the opening"
    -- The search is for the check of a program or the run of a query. Other claims have no route, and a
    -- search would use the budget.
    let searchable ← opened.withContext do
      let type ← instantiateMVars (← opened.getType)
      return (← checkProgram? type).isSome || Select.isQueryRun (← whnfR type)
    unless searchable do
      throwError "the opened claim is no check of a program and no claim about the run of a query"
    let .ok found ← search hints opened (retryExhausted := true) | throwError "no route closes the goal"
    let steps := found.steps
    let script ← `(tactic| ($opening:tactic; $[$steps:tactic];*))
    return (script, ← instantiateMVars goal)
  let some (some (script, proof)) := found | return none
  return some { proof, tactic := printableScript script }

/-- Try a derived-column law before opening the claim, then the closing tactics and the general search. -/
def defaultProof (proposition : Expr) : TermElabM (Option Proven) := do
  let goal ← mkFreshExprMVar proposition
  if let some step ← derivedColumnSteps? goal.mvarId! then
    return some { proof := ← instantiateMVars goal, tactic := printableScript step }
  if let some proven ← tryProof proposition then return some proven
  searchedProof proposition

end Belay.Sqlite.Check
