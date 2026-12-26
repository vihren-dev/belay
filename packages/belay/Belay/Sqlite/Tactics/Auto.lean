import Belay.Sqlite.Tactics.Run
import Belay.Sqlite.Tactics.Commute
import Belay.Sqlite.Tactics.Simplification
import Belay.Sqlite.Claims.Assertions
import Belay.Sqlite.Tactics.SearchBudget
import Belay.Sqlite.Claims.DerivedColumnSuccess

set_option doc.verso true

namespace Belay.Sqlite.Run
open Lean Meta Elab Term Tactic

/-- The routes of the search, in the order in which {lit}`sql_auto` tries them. -/
inductive Route where
  /-- The rules of preservation and commutation, with the hints of the call. -/
  | commute
  /-- The step rules, with the hints of the call, then one finishing step for each goal that stays. -/
  | run
  /-- The procedure of a SELECT, with the hints of the call: a claim about the results of a query, such as
  {lit}`returnsResult` or {lit}`returnsRows` of a run. -/
  | select
  /-- The grind tactic, with the hints of the call that name a declaration. Grind uses the local hypotheses by
  itself, so a hint that names one is left out. -/
  | grind

/-- The name of a route in messages. -/
def Route.label : Route → String
  | .commute => "sql_commute"
  | .run => "sql_run"
  | .select => "sql_select"
  | .grind => "grind"

/-- The routes in the order of the search. -/
def Route.all : List Route := [.commute, .run, .select, .grind]

/-- A closed search: the route that won and the explicit steps of its proof. -/
structure Found where
  /-- The route whose steps closed the goal. -/
  route : Route
  /-- The explicit steps that close the goal when they run again on it. -/
  steps : Array (TSyntax `tactic)

/-- Run one tactic on a goal, in a fresh goal list and without error recovery: an error in the tactic
fails the call, and the call returns the goals that the tactic leaves. -/
def runStrict (goal : MVarId) (script : TSyntax `tactic) : TermElabM (List MVarId) :=
  Term.withoutErrToSorry <| Tactic.run goal (Tactic.withoutRecover (evalTactic script))

/-- The steps that finish a goal that {lit}`sql_run` leaves, in the order in which they are tried: the
goal is a fact that holds by evaluation, by the SQL simp set, or by a decision in the kernel. -/
def finishingSteps : TermElabM (Array (TSyntax `tactic)) := do
  return #[← `(tactic| · intros; rfl), ← `(tactic| · intros; trivial),
    ← `(tactic| · intros; simp [sql_simp]; done), ← `(tactic| · intros; decide +kernel)]

/-- The first finishing step that closes the goal, with the state after it. A step that fails leaves no
trace. -/
def finishGoal (goal : MVarId) : TermElabM (Option (TSyntax `tactic)) := do
  for step in ← finishingSteps do
    let saved ← saveState
    try
      if (← runStrict goal step).isEmpty then return some step
    catch _ => pure ()
    saved.restore
  return none

/-- Run one route on the goal. The result is the explicit steps that close the goal; the call fails with the
reason when the route does not close it. -/
def runRoute (hints : Array (TSyntax `term)) (goal : MVarId) : Route → TermElabM (Array (TSyntax `tactic))
  | .commute => do
    let step ← `(tactic| sql_commute [$hints,*])
    unless (← runStrict goal step).isEmpty do throwError "it left premises open."
    return #[step]
  | .run => do
    let step ← `(tactic| sql_run [$hints,*])
    let mut steps := #[step]
    for stays in ← runStrict goal step do
      let some finish ← finishGoal stays
        | throwError "it left a goal that rfl, trivial, simp [sql_simp] and decide do not close."
      steps := steps.push finish
    return steps
  | .select => do
    let step ← `(tactic| sql_select [$hints,*])
    unless (← runStrict goal step).isEmpty do throwError "it left a goal open."
    return #[step]
  | .grind => do
    let local_ ← goal.withContext getLCtx
    let lemmas := hints.filter fun hint => hint.raw.isIdent && (local_.findFromUserName? hint.raw.getId).isNone
    let names ← lemmas.mapM fun hint => `(Lean.Parser.Tactic.grindParam| $(⟨hint.raw⟩):ident)
    let step ← if names.isEmpty then `(tactic| grind) else `(tactic| grind [$names,*])
    unless (← runStrict goal step).isEmpty do throwError "it did not close the goal."
    return #[step]

/-- The proof of the goal must be complete: no metavariable and no {lit}`sorry` stay in it. -/
def completeProof (goal : MVarId) : TermElabM Bool := do
  let proof ← instantiateMVars (mkMVar goal)
  return !proof.hasExprMVar && !proof.hasSorry

/-- Try the routes {lit}`sql_commute`, {lit}`sql_run`, {lit}`sql_select` and {lit}`grind` in this order on the main
goal, with the hints of the call. The routes are explicit tactics too, so a user can run each one alone. The tactic fails
with the reason of each route when none closes the goal, and the goal and the other goals stay as they were.
When a route closes the goal, the editor offers the steps of that route as a replacement of this call. -/
syntax (name := sqlAuto) "sql_auto" (" [" term,* "]")? : tactic

/-- Offer the steps as the replacement of the call syntax. The text puts each step on its own line at the
column of the call, so the replaced proof keeps the layout of the proof around it. -/
def suggestSteps (title : String) (stx : Syntax) (steps : Array (TSyntax `tactic)) : TacticM Unit := do
  let some range := stx.getRange? | return
  let (_, column) := Meta.Tactic.TryThis.getIndentAndColumn (← getFileMap) range
  let lines ← steps.mapM fun step => do
    return (← PrettyPrinter.ppTactic step).pretty
  let text := ("\n".pushn ' ' column).intercalate lines.toList
  Meta.Tactic.TryThis.addSuggestion stx { suggestion := .string text, toCodeActionTitle? := some fun _ => title }
    (origSpan? := stx) (header := title ++ ":")

/-! The search of {lit}`sql_auto` (ADR 0017, S6; ADR 0027, D6). The search tries four routes in a fixed
order: {lit}`sql_commute`, {lit}`sql_run` with the finishing steps of the SQL simp set, {lit}`sql_select`
and {lit}`grind`. Each route runs
on the goal alone, with the work limit of its share. For the default SQL checker, unused work after the first pass pays
for one retry of routes that reached their limits. Each attempt runs without error recovery, so a failed step never
becomes a hidden {lit}`sorry`. A route that fails leaves the goal and the state as they were. The result is
the list of explicit tactic steps of the route that closed the goal, so a caller can offer them as a proof
that does not search again. A proof that the search builds is checked by the kernel like any other proof. -/

/-- Try a derived-column law on a success or preservation claim with a schema premise.
The quantified form tries a NULL sample for a SQL value parameter. The law checks that
all values give the same statement syntax. Each check inspects the migration shape before
evaluating the catalog. Failure restores the goal for the other proof routes. -/
def derivedColumnSteps? (goal : MVarId) : TermElabM (Option (TSyntax `tactic)) := goal.withContext do
  let claim := (← instantiateMVars (← goal.getType)).consumeMData
  let quantified := claim.isForall
  let body := if quantified then claim.bindingBody! else claim
  let step ← if body.isAppOfArity ``Migration.QueryPreserves 5 then
      if !body.getAppArgs[3]!.isLambda || !body.getAppArgs[3]!.bindingBody!.isAppOf ``Database.HasCatalog then
        return none
      if quantified then
        `(tactic| exact DerivedColumnMigration.preserves_of_check_forall _ Value.null id (fun _ => rfl) (by decide +kernel))
      else
        `(tactic| exact DerivedColumnMigration.preserves_of_check id (by decide +kernel))
    else if !quantified && body.isAppOfArity ``Succeeds 5 then
      if !body.getAppArgs[4]!.isLambda || !body.getAppArgs[4]!.bindingBody!.isAppOf ``Database.HasCatalog then
        return none
      `(tactic| exact DerivedColumnMigration.succeeds_of_check (by decide +kernel))
    else return none
  return (← Check.withinBudget (Check.searchShare.units (← Check.remainingUnits)) <| Check.attempt do
    unless (← runStrict goal step).isEmpty && (← completeProof goal) do throwError "the law left an open goal"
    return step).join

/-- Search the routes in order for a proof of the goal. The work limit of the call is shared by the routes
left in the pass. With {lit}`retryExhausted = true`, retry exhausted routes once with the work
remaining after the first pass. Reserve half of each first share for the retry so a
long proof can start again after inexpensive routes fail. The default {lit}`false` gives each route one share. A route that fails, runs out of its share, or builds an incomplete proof leaves
the goal and the state as they were, and its reason goes into the error. -/
def search (hints : Array (TSyntax `term)) (goal : MVarId) (retryExhausted : Bool := false) : TermElabM (Except String Found) := do
  let mut reasons : Array String := #[]
  let mut exhausted : List Route := []
  for retry in Check.searchPasses retryExhausted do
    let routes := if retry then exhausted.reverse else Route.all
    let mut left := routes.length
    for route in routes do
      let fair := (← Check.remainingUnits) / left
      let share := if retryExhausted && !retry then fair / 2 else fair
      left := left - 1
      let saved ← saveState
      try
        let outcome ← Check.withinBudget share do
          let steps ← runRoute hints goal route
          unless ← completeProof goal do throwError "its proof is incomplete."
          return steps
        if let some steps := outcome then return .ok { route, steps }
        unless retry do
          exhausted := route :: exhausted
          reasons := reasons.push s!"- {route.label}: it used the work limit of its share."
      catch error =>
        unless retry do
          let text ← error.toMessageData.toString
          reasons := reasons.push s!"- {route.label}: {(text.splitOn "\n").head!}"
      saved.restore
  return .error ("\n".intercalate reasons.toList)

/-! The tactic {lit}`sql_auto` (ADR 0017, S6). It first tries a derived-column law on a claim with a schema premise. If that fails, it runs the search of {lit}`Belay.Sqlite.Tactics.Auto` and, when the
search closes the goal, offers the explicit steps of the winning route as a replacement for the call. The
replacement names the rules that the route used and runs the same steps in the same goal, so it proves the
goal again without a search. -/

/-- Run {lit}`sql_auto`: try a derived-column law, then search with the supplied hints for a proof of the main goal and, if one exists, close the goal and offer the
explicit steps as a suggestion in place of the call. -/
@[tactic sqlAuto] def evalSqlAuto : Tactic := fun stx => do
  let hints : Array (TSyntax `term) := match stx with
    | `(tactic| sql_auto [$hints,*]) => hints.getElems
    | _ => #[]
  let goal ← getMainGoal
  let siblings := (← getGoals).drop 1
  if let some step ← derivedColumnSteps? goal then
    setGoals siblings
    suggestSteps "Replace sql_auto with its steps" stx #[step]
    return
  match ← search hints goal with
  | .error reasons =>
    throwError "sql_auto did not close the goal. The routes failed:\n{reasons}\nRun one of these tactics alone to see the goals that it leaves."
  | .ok found =>
    setGoals siblings
    suggestSteps "Replace sql_auto with its steps" stx found.steps

end Belay.Sqlite.Run
