import Belay.Sqlite.Programs.Automation.SqlRunDelete
import Belay.Sqlite.Programs.Automation.SqlSelect
import Belay.Sqlite.Programs.Automation.SqlRunPermitted
import Belay.Sqlite.Programs.Claims.CompileSelect

set_option doc.verso true

/-! The tactic {lit}`sql_run` (ADR 0017, S6). It reduces the check of a SQL program to the obligations
that the public step rules leave: for each sent statement the resolution, the table, the model's
coverage, and the goals for the success and the failure of the step, then the check of the rest of the
program at the reached connection. A sent statement of a kind with a kind rule ({lit}`step_rule`) goes through
{lit}`Sql.check_send_of_rule`, and its goals are the cases of the rule that continue. The check of a query of one SELECT goes first to the procedure of
{lit}`sql_select`, which proves it from the catalog of the database; when that procedure does not close
it, the step rule of the read applies. Every rule is a theorem; the tactic only applies them, so a proof it
builds is checked by the kernel like any other proof. -/

namespace Belay.Sqlite.Run
open Lean Meta Elab Tactic Term

/-- The goals of the program after one rule, each processed by its role. -/
partial def runGoal (hints : Hints) (first : Bool) (fuel : Nat) (goal : MVarId) : TacticM (List MVarId) :=
  withFreshMacroScope <| goal.withContext do
  if fuel == 0 then return ← stuck first goal "the program unfolds without end."
  let goal ← enterCheck goal
  let some program ← checkProgram? (← goal.getType)
    | if first then
        throwError "sql_run accepts a last-output equivalence (left ~ right on catalog), a SQL program check, a triple, or the goal that mvcgen leaves for one. This goal is none of these. Use another tactic, or state the claim with Sql.check."
      else return [goal]
  let apply (tactic : TSyntax `tactic) : TacticM (List MVarId) := do
    setGoals [goal]
    evalTactic tactic
    let goals ← getGoals
    let mut open_ := []
    for new in goals do
      open_ := open_ ++ (← runGoal hints false (fuel - 1) new)
    return open_
  match ← classifyProgram program with
  | .bind => apply (← `(tactic| refine (Sql.check_bind _ _ _ _).2 ?_))
  | .pure => apply (← `(tactic| refine (Sql.check_pure _ _ _).2 ?_))
  | .map => apply (← `(tactic| refine (Sql.check_map _ _ _ _).2 ?_))
  | .branch => apply (← `(tactic| split))
  | .single script => runRead hints first fuel goal script true
  | .query script => runRead hints first fuel goal script false
  | .send script => runSend hints first fuel goal script
  | .raw => stuck first goal "the program is a raw execution step."
  | .opaque => stuck first goal "the program is a variable or an unknown term."
  | .definition _ =>
    match ← unfoldDefinition? program with
    | none => stuck first goal "the program is a definition that does not unfold."
    | some unfolded =>
      let target ← whnfR (← goal.getType)
      let goal ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 unfolded))
      runGoal hints first (fuel - 1) goal
where
  /-- Apply the rule of a read to a goal whose program is a single or a query of one SELECT
  statement. The procedure of {lit}`sql_select` proves the check of a query first. When it does not
  close it and evaluation gives the rows of one result, the program continues with these rows
  ({name}`rowsRead?`). Else, when evaluation shows that the query is ready, the rule
  {name}`Sql.check_query_meaning` gives a goal over the meaning of the query ({name}`meaningRead?`),
  in which the program continues.
  Otherwise the goals of the rule are the model coverage and the post for every selected output. -/
  runRead (hints : Hints) (first : Bool) (fuel : Nat) (goal : MVarId) (script : Expr) (single : Bool) : TacticM (List MVarId) := do
    let some (statement, values, rest) ← firstStatement? script
      | stuck first goal "the script is not a list of statements that Lean can read."
    unless ← isLast rest do return ← stuck first goal "a query reads one statement, and the script has more."
    unless (← statementKind? statement) == some ``Model.Syntax.Statement.select do
      return ← stuck first goal "only a SELECT statement has a rule for its rows."
    let (statement, values) := (← exprToSyntax statement, ← exprToSyntax values)
    unless single do
      if ← closesBySelect hints goal then return []
      if let some entered ← rowsRead? goal statement values then
        return ← runGoal hints false (fuel - 1) entered
      if let some entered ← meaningRead? hints goal statement values then
        return ← runGoal hints false (fuel - 1) entered
    setGoals [goal]
    if single then
      evalTactic (← `(tactic| refine Sql.check_single_select (statement := $statement) (values := $values) rfl rfl ?modeled ?reached))
    else
      evalTactic (← `(tactic| refine Sql.check_query_select (statement := $statement) (values := $values) rfl rfl ?modeled ?reached))
    processPremises hints fuel (← getGoals)
  /-- Whether the procedure of {lit}`sql_select` closes the check of a query. When it does not, or when
it stops at the depth limit of the elaborator, the state, the goal and the messages stay as they were, and the
step rule of the read applies. -/
  closesBySelect (hints : Hints) (goal : MVarId) : TacticM Bool := do
    let saved ← Tactic.saveState
    -- The depth limit of the elaborator also gives the step rule; other runtime limits stop.
    let closed ← tryCatchRuntimeEx
      (return (← Select.selectGoal hints Select.selectFuel goal).isEmpty) fun error =>
        if error.isRuntime && !error.isMaxRecDepth then throw error else pure false
    if closed then return true
    saved.restore
    return false
  /-- Apply the rule of a sent script to a goal. A script of several statements is split after its first
  statement, so that each statement gets its own rule at the context that the earlier ones reach. A visible SELECT uses its syntax rule, which
  requires only its syntax. For other sends {name}`applyKindRule` tries the exact equations using the supplied resolutions.
  If no supplied resolution selects a rule for a DELETE, {name}`catalogDelete?` tries a catalog hint on a fresh
  connection. A local hypothesis can then close a remaining goal.
  The cases of a kind rule that fail are closed when their trace is not error-free. -/
  runSend (hints : Hints) (first : Bool) (fuel : Nat) (goal : MVarId) (script : Expr) : TacticM (List MVarId) := do
    let some (statement, values, rest) ← firstStatement? script
      | stuck first goal "the script is not a list of statements that Lean can read."
    if !(← isLast rest) then
      let pair ← mkAppM ``Prod.mk #[statement, values]
      let first ← mkAppM ``Script.mk #[← mkListLit (← inferType pair) [pair]]
      let second ← mkAppM ``Script.mk #[rest]
      setGoals [goal]
      evalTactic (← `(tactic| refine (check_send_append $(← exprToSyntax first) $(← exprToSyntax second) _ _).2 ?_))
      let mut open_ := []
      for new in ← getGoals do open_ := open_ ++ (← runGoal hints false (fuel - 1) new)
      return open_
    let syntaxKind ← statementKind? statement
    if syntaxKind == some ``Model.Syntax.Statement.select then
      setGoals [goal]
      evalTactic (← `(tactic| refine' Sql.check_send_select ?isSelect ?modeled ?reached))
      return ← processPremises hints fuel (← getGoals)
    let explicit ← applyKindRule hints goal
    let inferred ← if explicit.isNone && syntaxKind == some ``Model.Syntax.Statement.delete then
      catalogDelete? hints goal script else pure none
    if let some (open_, cases) := explicit.orElse (fun _ => inferred) then
      let mut result := open_
      for case_ in cases do
        let failed := (← case_.getTag) == `failure
        for rest in ← runGoal hints false (fuel - 1) case_ do
          if inferred.isSome && (← rest.withContext <| rest.assumptionCore) then continue
          result := result ++ (← if failed then closeFailure rest else pure [rest])
      return result
    stuck first goal "no hint or hypothesis gives a resolved kind for this send."
  /-- Process the premises that a rule leaves. A premise about the context is closed from the hints or stays
  open. An outcome premise is entered, and the rest of the program runs inside it. The outcome premises stay
  open when a premise that they depend on is open. -/
  processPremises (hints : Hints) (fuel : Nat) (goals : List MVarId) : TacticM (List MVarId) := do
    let mut open_ := []
    let mut blocked := false
    -- A variable of the rule, such as the resolution state, takes the tag of the goal that the rule is applied to,
    -- which can be the name of a premise. Only a goal about a proposition is a premise.
    let premises ← goals.filterM fun new => do
      return premiseNames.contains (← new.getTag).eraseMacroScopes && (← isProp (← new.getType))
    let variables := goals.filter fun new => !premises.contains new
    for new in premises do
      let tag := (← new.getTag).eraseMacroScopes
      if let some names := roleOf tag then
        if blocked then
          open_ := open_ ++ [new]
        else
          let (_, entered) ← new.introN names.length names
          open_ := open_ ++ (← runGoal hints false (fuel - 1) entered)
      else
        unless (← closeSide hints tag new) || (← closesModeledByEvaluation hints tag new) do
          open_ := open_ ++ [new]
          blocked := blocked || blockingPremises.contains tag
    return (← variables.filterM fun data => return !(← data.isAssigned)) ++ open_

/-- Compile both scripts on one catalog and compare their certified last outputs.
Leave the equality open when the compiled plans need another law. -/
private def compareLastOutputs (left right catalog : Expr) : TacticM Unit := do
  let certificate (script : Expr) (side : String) := do
    let plan ← mkAppM ``Script.compileScan? #[script, catalog]
    unless (← whnf plan).isAppOf ``Option.some do
      throwError "sql_run: unsupported query on the {side} of ~"
    let compiled ← mkAppM ``Option.get #[plan, ← mkEqRefl (mkConst ``Bool.true)]
    mkAppM ``Subtype.property #[compiled]
  let lhs ← certificate left "left"
  let rhs ← certificate right "right"
  let saved ← Tactic.saveState
  liftMetaTactic fun goal => do goal.apply (← mkAppM ``CompiledScript.same_of_eq #[lhs, rhs])
  let target ← instantiateMVars (← getMainTarget)
  let compare ← if target.hasFVar then `(tactic| with_unfolding_all rfl) else `(tactic| decide +kernel)
  let equal ← tryCatchRuntimeEx (do withoutRecover (evalTactic compare); pure true) fun error =>
    if error.isRuntime && !error.isMaxRecDepth then throw error else pure false
  if equal then return
  saved.restore
  let same ← mkAppM ``LastOutputPlan.sameLastOn_iff
    #[← mkAppM ``CompiledScript.correct #[lhs], ← mkAppM ``CompiledScript.correct #[rhs]]
  liftMetaTactic fun goal => do goal.apply (← mkAppM ``Iff.mpr #[same])
  evalTactic (← `(tactic| intro db schema env complete))

/-- Compare the compiled plans of a last-output equivalence, or apply the step rules to the check
of a SQL program. Leave any open obligations for the caller. The optional terms are hints: each is tried against each premise about the context, for
example the resolution of a statement. The rule of a read whose step gives rows
({name}`Sql.check_query_of_rows`) is the exception: the kernel must compute the output of the step,
and the hints and the hypotheses do not give it. For a plain DELETE on a fresh connection, a
catalog hint supplies the resolution and target table. The tactic also tries the DELETE coverage rule. -/
syntax (name := sqlRun) "sql_run" (" [" term,* "]")? : tactic

/-- Run {lit}`sql_run`: process the main goal and put the open obligations in place of it. -/
@[tactic sqlRun] def evalSqlRun : Tactic := fun stx => do
  let hints : Hints := match stx with
    | `(tactic| sql_run [$hints,*]) => hints.getElems
    | _ => #[]
  let goal ← getMainGoal
  match_expr ← goal.getType with
  | Script.SameLastOn left right catalog => goal.withContext <| focus <| compareLastOutputs left right catalog
  | _ =>
    let siblings := (← getGoals).drop 1
    let remaining ← runGoal hints true traversalFuel goal
    let tidied ← remaining.mapM tidy
    setGoals (tidied ++ siblings)

end Belay.Sqlite.Run
