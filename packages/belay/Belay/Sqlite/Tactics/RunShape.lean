import Belay.Sqlite.Claims.Reads

set_option doc.verso true

/-! What {lit}`sql_run` reads from a goal (ADR 0017, S6): the program of a check goal, the head of the
program, and the first statement of a sent script. These functions only inspect terms. They prove nothing,
so a wrong answer can make the tactic fail but cannot make it accept a false goal: every proof step
that uses the answer is a checked rule. -/

namespace Belay.Sqlite.Run
section
open Lean Meta

/-- The program, as {name}`Sql.check` takes it, when the goal is a check after reducible unfolding.
The unfolding turns {name}`Sql.ifOk` and {name}`Sql.andOk` into checks. -/
def checkProgram? (goal : Expr) : MetaM (Option Expr) := do
  let goal ← whnfR goal
  return if goal.isAppOfArity ``Sql.check 4 then some (goal.getArg! 1) else none

/-- The kinds of program that {lit}`sql_run` treats in its own way. -/
inductive Head where
  /-- {name}`Sql.bind`, the {lit}`>>=` of a {lit}`do` block. -/
  | bind
  /-- {name}`Sql.pure`. -/
  | pure
  /-- {name}`Sql.map`. -/
  | map
  /-- {name}`send`, with its script. -/
  | send (script : Expr)
  /-- {name}`single`, with its script. -/
  | single (script : Expr)
  /-- {name}`query`, with its script. -/
  | query (script : Expr)
  /-- A branch of Lean: {lit}`if`, {lit}`match`; {lit}`split` opens its cases. -/
  | branch
  /-- A raw {name}`Sql.exec`; the tactic has no rule for a program that is not built by the public
  constructors. -/
  | raw
  /-- A defined program, to unfold. -/
  | definition (name : Name)
  /-- Another term, for example a variable. -/
  | opaque

/-- The head of a program, after the reducible unfolding of the monad instance. -/
def classifyProgram (program : Expr) : MetaM Head := do
  let program ← withTransparency .instances (whnf program)
  let head := program.getAppFn
  match head.constName? with
  | some name =>
    if name == ``Sql.bind then return .bind
    else if name == ``Sql.pure then return .pure
    else if name == ``Sql.map then return .map
    else if name == ``Sql.exec then return .raw
    else if name == ``send then return .send (program.getArg! 0)
    else if name == ``single then return .single (program.getArg! 0)
    else if name == ``query then return .query (program.getArg! 0)
    else if name == ``ite || name == ``dite then return .branch
    else if (← isMatcherApp program) then return .branch
    else return .definition name
  | none => return .opaque

/-- The first statement of a script, its values and the rest of the statements, when the script
reduces to a list of statements. A script that depends on a variable list is not reduced. -/
def firstStatement? (script : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let statements ← whnfD (← mkAppM ``Script.statements #[script])
  match_expr statements with
  | List.cons _ pair rest =>
    match_expr (← whnfD pair) with
    | Prod.mk _ _ statement values => return some (statement, values, rest)
    | _ => return none
  | _ => return none

/-- Whether the rest of a statement list is empty. -/
def isLast (rest : Expr) : MetaM Bool := do
  return (← whnfD rest).isAppOf ``List.nil

/-- The name of the constructor of {name}`Model.Syntax.Statement` that builds a statement, when it reduces to
one. A statement that is a variable or a field of a structure has no kind. A pragma has the name of the
constructor of {name}`Model.Syntax.Pragma` that builds it, because the pragmas that set a value and those that
read a table have different rules. -/
def statementKind? (statement : Expr) : MetaM (Option Name) := do
  let statement ← whnfD statement
  let constructor? (term : Expr) : MetaM (Option Name) :=
    return term.getAppFn.constName?.filter (← getEnv).isConstructor
  let head ← constructor? statement
  if head == some ``Model.Syntax.Statement.pragma then
    return ← constructor? (← whnfD statement.getAppArgs[0]!)
  return head

/-! The rules that {lit}`sql_run` applies (ADR 0017, S6): for each kind of program step the public rule
and how the tactic treats each premise of the rule. The rules are theorems with their own proofs; this
module only chooses among them, so a wrong choice makes the tactic fail and cannot make it accept a false
goal. -/

open Lean Elab Tactic

/-- The most rules that one run of {lit}`sql_run` applies along one path of the program. The limit stops a
program that unfolds without end; a real program is far below it. -/
def traversalFuel : Nat := 400

/-- Only an open SELECT syntax check blocks traversal of its continuation. -/
def blockingPremises : List Name := [`isSelect]

/-- The premises used by the syntax rules for SELECT, query and single. -/
def premiseNames : List Name := [`modeled, `reached, `isSelect]

/-- The outcome premise of a read rule introduces the selected output and its choice witness.
The other premises ask the tactic to establish a condition before visiting the continuation. -/
def roleOf (premise : Name) : Option (List Name) :=
  if premise == `reached then some [`selected, `choice] else none

/-! The goal operations of {lit}`sql_run` (ADR 0017, S6): closing a premise from the hints and hypotheses,
inspecting the resolution premise of a kind rule, bringing a triple to its check, and reporting where the tactic stopped.
Each operation changes the goal only by applying a theorem or by introducing variables, so the proof term
that the tactic builds is checked by the kernel. -/

end

section
open Lean Meta Elab Tactic Term

/-- The hints that the user passes: terms whose types close premises of the rules. -/
abbrev Hints := Array (TSyntax `term)

/-- The premises that hold by {lit}`rfl` once the program is known: the shape of a script. -/
def premisesByRfl : List Name := [`isSelect]

/-- Try to close a premise about the context. The attempts are, in order, the hints, each also with all definitions
unfolded (a resolution of CREATE TABLE needs it), the hypotheses and the facts that follow from a fresh start. A premise that no attempt closes stays open. -/
def closeSide (hints : Hints) (tag : Name) (goal : MVarId) : TacticM Bool := goal.withContext do
  let mut attempts : Array (TSyntax `tactic) := #[]
  if premisesByRfl.contains tag then
    attempts := attempts ++ #[← `(tactic| exact rfl), ← `(tactic| with_unfolding_all exact rfl)]
  for hint in hints do
    attempts := attempts ++ #[← `(tactic| exact $hint), ← `(tactic| with_unfolding_all exact $hint)]
    unless hint.raw.getKind == ``Lean.Parser.Term.anonymousCtor do
      attempts := attempts ++ #[← `(tactic| exact $hint _), ← `(tactic| exact $hint _ _), ← `(tactic| exact $hint _ _ _),
        ← `(tactic| exact $hint _ rfl), ← `(tactic| exact $hint _ _ rfl)]
  attempts := attempts.push (← `(tactic| assumption))
  attempts := attempts.push (← `(tactic| exact ExecutionContext.initial_holds_valid _ _))
  for attempt in attempts do
    try
      setGoals [goal]
      withoutRecover (Term.withoutErrToSorry (evalTactic attempt))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
  return false

/-- Close the goal of a failed step when its trace is not error-free: the final property of a conditional
claim ({name}`Sql.ifOk`) then requires nothing. The error is a hypothesis of the step rule, or the output
{lit}`.error` that a kind rule gives. -/
def closeFailure (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  setGoals [goal]
  try
    evalTactic (← `(tactic| first
      | (intro allOk; simp [List.allOk, ResponseStatus.ok, ExecutionContext.next, *] at allOk; done)
      | (intro allOk; simp [List.allOk, ResponseStatus.ok, ExecutionContext.next, Model.Output.isError] at allOk; done)
      | (intro allOk; simp [List.allOk, ResponseStatus.ok, ExecutionContext.next, *] at allOk)))
    return (← getGoals)
  catch _ => return [goal]

/-- Show an open goal in the form of the claim: remove the postcondition wrapper and the application of the
claim to the start. -/
def tidy (goal : MVarId) : TacticM MVarId := goal.withContext do
  setGoals [goal]
  try
    evalTactic (← `(tactic| (try dsimp only [Std.Do.PostCond.noThrow]); (try simp only [Std.Do.SPred.down_pure_nil])))
  catch _ => pure ()
  return (← getGoals).headD goal

/-- Report the place where the tactic stopped. Before the first rule, the whole tactic fails with the reason, so
that an alternative such as {lit}`first` can try another tactic from the unchanged goal. After a rule, the
goal stays as an obligation and the reason is a warning. -/
def stuck (first : Bool) (goal : MVarId) (reason : String) : TacticM (List MVarId) := do
  if first then
    throwError "sql_run cannot start: {reason} Prove this goal with the public rules, for example Sql.check_bind and Sql.check_exec."
  logWarning m!"sql_run stopped: {reason} The goal stays open."
  return [goal]

/-- Bring a goal that is a standard triple, or a verification condition of one, to the check of the program.
A triple becomes a check from every context that meets its precondition; a condition that mvcgen leaves,
{lit}`∀ state, pre → (wp⟦program⟧ post state).down`, becomes the check at the introduced state. An equation
{lit}`state = context` among the introduced hypotheses, or among the hypotheses of a goal that is already a
check, is used to replace the state. Other goals stay. -/
def enterCheck (goal : MVarId) : TacticM MVarId := goal.withContext do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  if type.isAppOf ``Std.Do.Triple then
    setGoals [goal]
    evalTactic (← `(tactic| refine Sql.triple_iff_check.2 ?_))
    let goal ← getMainGoal
    let (fvars, goal) ← goal.intros
    return ← substEquations goal fvars
  let isWp (body : Expr) : Bool := body.isAppOf ``ULift.down && body.getAppArgs.back!.isAppOf ``Std.Do.WP.wp
  let isCondition ← forallTelescope type fun binders body => pure (!binders.isEmpty && isWp body)
  if isCondition then
    let (fvars, goal) ← goal.intros
    return ← substEquations goal fvars
  if isWp type then
    setGoals [goal]
    evalTactic (← `(tactic| refine (Sql.wp_down_iff_check _ _ _).2 ?_))
    return ← getMainGoal
  substLocalEquations goal
where
  /-- Replace a state variable of the goal by the context that an equation of the local context gives, as in the
  goal that mvcgen leaves for the program of a triple. -/
  substLocalEquations (goal : MVarId) : TacticM MVarId := goal.withContext do
    let mut goal := goal
    for local_ in (← getLCtx) do
      if local_.isImplementationDetail then continue
      if let some (_, .fvar stateVar, _) := (← instantiateMVars local_.type).eq? then
        if (← goal.getType).containsFVar stateVar then
          try goal := (← substCore goal local_.fvarId (symm := false) (tryToSkip := true)).2 catch _ => pure ()
    return goal
  /-- Replace each introduced variable that an introduced equation defines, so that the hints speak about the
  initial context and not about a name for it. -/
  substEquations (goal : MVarId) (fvars : Array FVarId) : TacticM MVarId := goal.withContext do
    let mut goal := goal
    for fvar in fvars do
      let type ← instantiateMVars (← fvar.getType)
      if let some (_, .fvar _, _) := type.eq? then
        try goal := (← substCore goal fvar (symm := false) (tryToSkip := true)).2 catch _ => pure ()
    return goal

/-- The premise of a kind rule that the resolution of the statement closes: the first new goal whose type is an
equation for {name}`Model.resolveStatement`, after reducible definitions around it are unfolded. The name of the
premise does not matter. -/
def resolutionPremise (goals : List MVarId) : MetaM (Option MVarId) :=
  goals.findM? fun new => do
    let some (_, side, _) := (← whnfR (← instantiateMVars (← new.getType))).eq? | return false
    return side.isAppOf ``Model.resolveStatement

/-- Ask the hints for the resolution of this step with the resolved statement and
post-resolution state left as variables. A proof lets rule selection compare the
resolved data without elaborating all the hints again for each candidate. If a hint
needs the expected kind to elaborate, selection still tries it on the individual rules. -/
def hintedResolution (hints : Hints) (equation : MVarId) : TacticM (Option Expr) := equation.withContext do
  let saved ← Tactic.saveState
  try
    let some (_, step, _) := (← whnfR (← equation.getType)).eq? | return none
    let #[context, _, _, connection, statement, _] := step.getAppArgs | return none
    unless step.isAppOf ``Model.runScriptStep do return none
    let lhs ← mkAppM ``Model.resolveStatement #[context, ← mkAppM ``Model.Connection.resolveState #[connection], statement]
    let resolved ← mkFreshExprMVar (mkConst ``Model.Resolved.Statement)
    let after ← mkFreshExprMVar (mkConst ``Model.ResolveState)
    let pair ← mkAppM ``Prod.mk #[resolved, after]
    let result ← whnf (← inferType lhs)
    let rhs ← mkAppOptM ``Except.ok #[some result.getAppArgs[0]!, none, some pair]
    let proof ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
    if ← closeSide hints `found proof.mvarId! then
      let proof ← instantiateMVars proof
      unless proof.hasExprMVar do return some proof
  catch _ => pure ()
  saved.restore
  return none

/-! Close the support obligation of a send using hints or the guards of its resolved statement. -/

end

open Lean Meta Elab Tactic

/-- Close the premise {lit}`modeled` of {name}`Sql.check_send_of_rule` with the guards of the step: when the
validity premise {lit}`valid` is closed, {name}`Model.step_guards_hold` gives the guards
({name}`Model.Resolved.Statement.StepGuards`) of the resolved statement {lit}`found`, and the attempt simplifies the
premise with them. The result tells whether the premise is closed; when it is not, the goal is unchanged. -/
def closeModeledByGuards (found valid : Expr) (goal : MVarId) : TacticM Bool := goal.withContext do
  let valid ← instantiateMVars valid
  if valid.hasExprMVar then return false
  let saved ← Tactic.saveState
  try
    setGoals [goal]
    withoutRecover <| Term.withoutErrToSorry <| evalTactic (← `(tactic|
      (have guards := Belay.Sqlite.Model.step_guards_hold $(← Term.exprToSyntax found) rfl ($(← Term.exprToSyntax valid)).1
       simp only [Model.Resolved.Statement.StepGuards] at guards
       simp [Model.RunStep.continues, guards])))
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  saved.restore
  return false

/-- Close the premise {lit}`modeled` of {name}`Sql.check_send_of_rule`: from the hints and the hypotheses, then with
the guards of the step ({name}`closeModeledByGuards`). When neither closes it,
{name}`Model.RunStep.continues_of_rule` carries it over the kind rule {lit}`rule` to the step itself, and the hints
and the hypotheses get one more attempt. The result is the premise that stays open, with the tag {lit}`modeled`:
about the step when the carry-over applies, else unchanged. The open premise about the step has the kind rule as the
hypothesis {lit}`rule`, so that a proof can rewrite the step to its cases without the name of the step function. -/
def closeModeled (hints : Hints) (rule found valid : Expr) (goal : MVarId) : TacticM (List MVarId) := do
  if ← closeSide hints `modeled goal then return []
  if ← closeModeledByGuards found valid goal then return []
  let saved ← Tactic.saveState
  try
    setGoals [goal]
    evalTactic (← `(tactic| refine Model.RunStep.continues_of_rule $(← Term.exprToSyntax rule) ?_))
    let step ← getMainGoal
    step.setTag `modeled
    if ← closeSide hints `modeled step then return []
    let (_, step) ← (← step.assert `rule (← inferType rule) rule).intro1P
    step.setTag `modeled
    return [step]
  catch _ =>
    saved.restore
    return [goal]

end Belay.Sqlite.Run
