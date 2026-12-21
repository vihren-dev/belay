import Belay.Sqlite.Tactics.SelectSteps

set_option doc.verso true

/-! Evaluation of a closed term of data by the kernel, for the premises of the SELECT rules that a
computation decides: the query to which a statement resolves on a fixed catalog, and the table at a
catalog position. The procedure of {lit}`sql_select` reads the value of such a term to choose the next
rule; the proof is {lit}`Eq.refl`, which the kernel checks again when it checks the declaration. No
compiled code runs. -/

namespace Belay.Sqlite.Select
open Lean Meta

/-- The value of a normalized byte: its literal {lit}`OfNat.ofNat n`, or the constructor form
{lit}`UInt8.ofBitVec (BitVec.ofFin ⟨n, _⟩)`. -/
def byteValue? (byte : Expr) : Option Nat :=
  if byte.isAppOfArity ``OfNat.ofNat 3 then byte.appFn!.appArg!.rawNatLit?
  else byte.getAppArgs.back? >>= (·.getAppArgs.back?) >>= (·.getAppArgs[1]?) >>= (·.rawNatLit?)

/-- The bytes of a normalized byte list. -/
partial def normalizedBytes? (list : Expr) : Option (List UInt8) :=
  match list.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, head, tail]) => do
    return (← byteValue? head).toUInt8 :: (← normalizedBytes? tail)
  | _ => none

/-- The literal of a normalized value of a type whose values Lean writes as literals: a string, or a
byte. The literal is definitionally equal to the value. -/
def literalOf? (type value : Expr) : Option Expr :=
  if type.isConstOf ``String then do
    let bytes ← value.getAppArgs[0]? >>= (·.getAppArgs[0]?) >>= (·.getAppArgs[1]?) >>= normalizedBytes?
    let text ← String.fromUTF8? ⟨bytes.toArray⟩
    return mkStrLit text
  else if type.isConstOf ``UInt8 then do
    return toExpr (← byteValue? value).toUInt8
  else none

/-- The normal form of a term of data: the kernel's weak head normal form, and the same for each field
of a constructor, except type parameters and proofs. A string or a byte becomes its literal. A term that
the kernel cannot reduce to a constructor stays as the kernel leaves it. -/
partial def kernelNormalize (term : Expr) : MetaM Expr := do
  if term.isLit then return term
  let environment ← getEnv
  let reduced ← match Kernel.whnf environment (← getLCtx) term with
    | .ok reduced => pure reduced
    | .error _ => throwError "sql_select: the kernel cannot evaluate{indentExpr term}"
  let .const name _ := reduced.getAppFn | return reduced
  let some (.ctorInfo info) := environment.find? name | return reduced
  let mut fields := reduced.getAppArgs
  for index in [info.numParams:fields.size] do
    let field := fields[index]!
    unless ← isProof field do
      fields := fields.set! index (← kernelNormalize field)
  let value := mkAppN reduced.getAppFn fields
  return (literalOf? (← whnfR (← inferType value)) value).getD value

/-- The value of a normalized natural number: a literal, or {lit}`Nat.succ` and {lit}`Nat.zero`. -/
partial def naturalValue? (term : Expr) : Option Nat :=
  match term.rawNatLit? <|> term.nat? with
  | some value => some value
  | none =>
    if term.isAppOfArity ``Nat.succ 1 then (naturalValue? term.appArg!).map (· + 1)
    else if term.isConstOf ``Nat.zero then some 0 else none

/-- The value of a closed natural-number term, computed by the kernel; {lean}`(none : Option Nat)` when
the term has variables or does not normalize to a number. -/
def evaluateNatural? (term : Expr) : MetaM (Option Nat) := do
  if term.hasMVar || term.hasFVar || term.hasLooseBVars then return none
  try return naturalValue? (← kernelNormalize term) catch _ => return none

/-- A catalog output term supplies all seven arguments of {name}`Model.statementOutputAt`. -/
private def isCatalogOutput (term : Expr) : Bool := term.isAppOfArity ``Model.statementOutputAt 7

/-- The proof of a closed equation that evaluation decides, as an auxiliary theorem that the kernel
checks at once. For a catalog output equation, try reflexivity first because both sides can
compute the same output with variable runtime rows. Other equations try a decision first. The result
is {lit}`none` when the kernel accepts neither proof, for example when its recursion is too deep. -/
def evaluationProof? (equation : Expr) : MetaM (Option Expr) := do
  let some (_, left, _) := equation.eq? | return none
  let decision : MetaM Expr := do
    let instance_ ← synthInstance (mkApp (mkConst ``Decidable) equation)
    return mkApp3 (mkConst ``of_decide_eq_true) equation instance_ (← mkEqRefl (mkConst ``Bool.true))
  let proofs := if isCatalogOutput left then
    [mkEqRefl left, decision]
  else [decision, mkEqRefl left]
  for proof in proofs do
    try return some (← mkAuxTheorem equation (← proof)) catch _ => pure ()
  return none

/-- For a catalog output equation, normalize just the closed resolution and infer the resolved
statement used by the right-hand output. The clock, index, connection and values can contain
variables. A match proposes an instantiation; {name}`evaluationProof?` checks the entire equation. -/
private def inferOutputStatement (left right : Expr) : MetaM Bool := do
  let_expr Model.statementOutputAt context schema statement _ _ _ _ := left | return false
  let_expr Model.resolvedStepOutput _ _ _ _ expected _ := right | return false
  let resolution := mkApp3 (mkConst ``Model.resolveStatement) context schema statement
  if resolution.hasMVar || resolution.hasFVar || resolution.hasLooseBVars then return false
  let .ok result := Kernel.whnf (← getEnv) (← getLCtx) resolution | return false
  let_expr Except.ok _ _ pair := result | return false
  let .ok fields := Kernel.whnf (← getEnv) (← getLCtx) pair | return false
  let_expr Prod.mk _ _ kind _ := fields | return false
  isDefEq expected (← kernelNormalize kind)

/-- Close a closed-data equation by kernel evaluation, or a catalog output equation by computing
its closed resolution. Unification can fill metavariables on the right. The kernel checks the
instantiated equation and a failed attempt restores the goal. -/
def closeByEvaluation (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let some (_, left, right) := type.eq? | return false
  let saved ← saveState
  try
    let unified ← if isCatalogOutput left && right.hasMVar then
      inferOutputStatement left right
    else if left.hasMVar || left.hasFVar || left.hasLooseBVars then
      pure false
    else
      isDefEq right (← kernelNormalize left)
    if unified then
      if let some proof ← evaluationProof? (← instantiateMVars type) then
        goal.assign proof
        return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-! The steps of the procedure of {lit}`sql_select`: closing a premise of a rule, applying a rule to the
goal (backward) and applying a rule to a hypothesis (forward). Each step changes the goal only by an
application of a proved theorem, so the kernel checks the proof that the procedure builds. A step that
fails leaves the goal and the metavariables as they were. -/

open Lean Meta Elab Tactic

/-- Whether a premise states that a statement has no permitted output: an equation whose left side
is {lit}`Resolved.Query.permittedOn` and whose right side is {lit}`none`. -/
def isPermittedOnNone (type : Expr) : Bool :=
  match type.eq? with
  | some (_, left, right) =>
    left.isAppOf ``Belay.Sqlite.Model.Resolved.Query.permittedOn && right.isAppOf ``Option.none
  | none => false

/-- Whether a premise states the overflow of a query in each arrangement: an equation whose left
side is {lit}`Resolved.Query.overflowOutcome`. -/
def isOverflowOutcome (type : Expr) : Bool :=
  match type.eq? with
  | some (_, left, _) => left.isAppOf ``Belay.Sqlite.Model.Resolved.Query.overflowOutcome
  | none => false

/-- Close a premise of a rule. The attempts are, in order: evaluation by the kernel of an equation
whose left side is closed data, the hypotheses, an arrangement of the canonical result for an
arrangement premise, each hint, {lit}`rfl`, {lit}`decide +kernel` for a
premise without variables, {lit}`sql_listed` for a premise without metavariables that a statement
has no permitted output ({name}`isPermittedOnNone`), the rule of a query without {lit}`SUM`
({name}`Model.Resolved.Query.overflowOutcome_of_sumFree`) for a premise without metavariables on
the overflow of a query ({name}`isOverflowOutcome`), and the simplifier with the evaluation laws
({lit}`sql_select_simp`) for a premise without metavariables. The hypotheses come before the hints:
in a premise with a metavariable, such as the catalog in {lit}`db.HasCatalog ?schema`, a
hypothesis names the instance of the claim, while a general hint such as {lit}`rfl` can choose an
instance ({lit}`db` itself) that the next premises cannot use. The kernel checks each proof at
once ({name}`closesChecked`). The result is {lean}`false`, with no change, when no attempt closes
it. -/
def closeSide (hints : Hints) (goal : MVarId) : TacticM Bool := goal.withContext do
  if ← goal.isAssigned then return true
  let type := (← instantiateMVars (← goal.getType)).consumeTypeAnnotations
  if ← closeByEvaluation goal then return true
  if ← closesWith goal (← `(tactic| assumption)) then return true
  if type.isAppOf ``Model.Bags.Ranked.arrange then
    if ← closesWith goal (← `(tactic| rw [← Belay.Sqlite.Model.Bags.Ranked.arrange_canon]
                                          <;> assumption)) then return true
  for hint in hints do
    if ← closesWith goal (← `(tactic| exact $hint)) then return true
  if ← closesChecked goal (← `(tactic| exact rfl)) then return true
  if !type.hasFVar && !type.hasMVar then
    if ← closesWith goal (← `(tactic| decide +kernel)) then return true
  if !type.hasMVar && isPermittedOnNone type then
    if ← closesChecked goal
        (← `(tactic| sql_listed)) then
      return true
  if !type.hasMVar && isOverflowOutcome type then
    if ← closesChecked goal
        (← `(tactic| exact Belay.Sqlite.Model.Resolved.Query.overflowOutcome_of_sumFree rfl _)) then
      return true
  if !type.hasMVar then
    if ← closesChecked goal (← `(tactic| (simp [sql_select_simp]; done))) then return true
  return false

/-- Close the premises of an instantiated rule, except the one at {lit}`skip`, in order, and check that
each argument that is not a proposition is assigned. -/
def closePremises (hints : Hints) (arguments : Array Expr) (skip : Option Nat) : TacticM (Except Refusal Unit) := do
  for index in [0:arguments.size] do
    if skip == some index then continue
    let argument := arguments[index]!
    let goal := argument.mvarId!
    if ← goal.isAssigned then continue
    let type ← instantiateMVars (← inferType argument)
    if ← isProp type then
      unless ← closeSide hints goal do return .error (.premise type)
    else if (← isClass? type).isSome then
      let some solution ← (try some <$> synthInstance type catch _ => pure none) | return .error (.premise type)
      unless ← isDefEq argument solution do return .error (.premise type)
  for argument in arguments do
    if (← instantiateMVars argument).hasExprMVar && !(← isProp (← inferType argument)) then
      if !(← argument.mvarId!.isAssigned) then return .error (.premise (← inferType argument))
  return .ok ()

/-- Apply a rule backward: its conclusion must match the goal; its last explicit premise becomes the new
goal, and the procedure closes every other premise. The premises are the binders of the stated type of
the rule: a conclusion such as a check ({lit}`Sql.check`) is not unfolded into more premises. -/
def applyBackward (hints : Hints) (goal : MVarId) (rule : Expr) : TacticM (Except Refusal MVarId) :=
  goal.withContext do
    let saved ← Tactic.saveState
    let (arguments, binders, conclusion) ← forallMetaTelescope (← inferType rule)
    let some continuation := (← explicitPremises arguments binders).back? | return .error .noMatch
    unless ← isDefEq conclusion (← goal.getType) do
      saved.restore
      return .error .noMatch
    match ← closePremises hints arguments (some continuation) with
    | .error refusal =>
      saved.restore
      return .error refusal
    | .ok () =>
      goal.assign (mkAppN rule arguments)
      return .ok arguments[continuation]!.mvarId!

/-- Whether a premise of a rule and a hypothesis can match without a long failed comparison: when both
are memberships, their collections have the same type, for example both are lists of the results of a
query, or both are bags of rows. Lean compares the collections of two memberships before their types, so
a premise about a bag of rows ({lit}`Bags.Ranked.toBag`) against a hypothesis about the results of a
query unfolds the evaluation of the query before the comparison fails. -/
def collectionTypesAgree (premise hypothesis : Expr) : MetaM Bool :=
  match premise.getAppFnArgs, hypothesis.getAppFnArgs with
  | (``Membership.mem, #[_, premiseCollection, _, _, _]), (``Membership.mem, #[_, hypothesisCollection, _, _, _]) =>
    isDefEq premiseCollection hypothesisCollection
  | _, _ => return true

/-- Apply a rule forward to a hypothesis: the last explicit premise whose type matches the hypothesis
takes it, the procedure closes every other premise, and the conclusion becomes a new hypothesis. A
membership premise is compared only with a membership hypothesis whose collection has the same type
({name}`collectionTypesAgree`). A conclusion that a hypothesis already states is not added again. -/
def applyForward (hints : Hints) (goal : MVarId) (rule : Expr) (hypothesis : FVarId) :
    TacticM (Except Refusal MVarId) := goal.withContext do
  let saved ← Tactic.saveState
  let (arguments, binders, conclusion) ← forallMetaTelescope (← inferType rule)
  let hypothesisType ← instantiateMVars (← hypothesis.getType)
  let mut taken : Option Nat := none
  for index in (← explicitPremises arguments binders).reverse do
    let premiseType ← instantiateMVars (← inferType arguments[index]!)
    let fits ← commitWhen do
      if ← collectionTypesAgree premiseType hypothesisType then isDefEq premiseType hypothesisType else return false
    if fits then
      arguments[index]!.mvarId!.assign (.fvar hypothesis)
      taken := some index
      break
  let some _ := taken | saved.restore; return .error .noMatch
  match ← closePremises hints arguments none with
  | .error refusal =>
    saved.restore
    return .error refusal
  | .ok () =>
    let fact ← instantiateMVars conclusion
    for declaration in ← getLCtx do
      if !declaration.isImplementationDetail && (← isDefEq declaration.type fact) then
        saved.restore
        return .error .noMatch
    let (_, next) ← (← goal.assert `fact fact (mkAppN rule arguments)).intro1P
    return .ok next

/-! The tactic {lit}`sql_select` (ADR 0027, D6): it proves a claim about the results of a SELECT by
proved phase rules. The procedure introduces the binders of the goal, applies an execution rule backward,
which turns a claim about a run, or the check of a query ({lit}`Sql.check`), into a claim about every
result that the model permits for the query,
then applies the rules of the other phases forward to the hypotheses that it introduces, splits the
facts that they give, and closes the last goal with the evaluation laws. The explicit hints run first,
in the given order, then the registered rules of the phase ({lit}`sql_select_rule`), in qualified
declaration-name order. A goal that the procedure cannot close stays open, with an explanation. -/

/-- Split a hypothesis that is an existential or a conjunction into its parts, and a hypothesis that a
list variable has a fixed length into its elements, until none is left; then substitute each variable
that a hypothesis equates to a term. The length can be any closed term, which the kernel computes. -/
partial def splitFacts (goal : MVarId) : MetaM MVarId := goal.withContext do
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars declaration.type)
    if type.isAppOf ``Exists || type.isAppOf ``And then
      let #[split] ← goal.cases declaration.fvarId | return goal
      return ← splitFacts split.mvarId
    if let some (_, left, right) := type.eq? then
      if left.isAppOfArity ``List.length 2 && left.appArg!.isFVar then
        let some length ← evaluateNatural? right | continue
        if length == 0 then continue
        let stated ← mkEq left (mkNatLit length)
        let proof ← mkExpectedTypeHint (.fvar declaration.fvarId) stated
        let proof ← mkAppM ``cons_of_length_succ #[proof]
        let next ← goal.assert `cells (← inferType proof) proof
        let next ← next.clear declaration.fvarId
        let (_, next) ← next.intro1P
        return ← splitFacts next
  substVars goal

/-- Apply forward rules to the hypotheses until no rule gives a new fact or the fuel ends, splitting the
facts after each step. Each rule applies at most once to the fact of a hypothesis
({name}`ruleFact`), so that a rule whose fact has a new witness does not repeat. The result is the goal and whether the fuel ended. -/
partial def saturate (hints : Hints) (fuel : Nat) (applied : Std.HashSet (String × Expr)) (goal : MVarId) :
    TacticM (MVarId × Bool) := do
  if fuel == 0 then return (goal, true)
  let goal ← splitFacts goal
  let hypotheses ← goal.withContext do
    return (← getLCtx).foldl (init := #[]) fun found declaration =>
      if declaration.isImplementationDetail then found else found.push declaration
  for hypothesis in hypotheses do
    let type ← instantiateMVars hypothesis.type
    let rules ← goal.withContext do candidates hints (phasesOfFact type)
    let fact := ruleFact type
    for rule in rules do
      let key := (ruleKey rule, fact)
      if applied.contains key then continue
      let some term ← goal.withContext (ruleTerm rule) | continue
      if let .ok next ← applyForward hints goal term hypothesis.fvarId then
        return ← saturate hints (fuel - 1) (applied.insert key) next
  return (goal, false)

/-- The refusal of a goal that is no claim about the results of a query. -/
def unknownShape : MessageData :=
  m!"sql_select proves a claim about the results of a query: returnsResult or returnsRows of a run, the \
    check of a query (Sql.check), or a goal whose target or hypotheses read the results or a phase of a \
    resolved query (Resolved) or the rows of a table (Database.scanAt). This goal is none of these, and no \
    hint applies to it. Use another tactic, or pass a rule as a hint."

/-- Whether a goal target in weak head normal form is a claim about the run of a query: an observation of the
result of a run ({lit}`Run.returnsResult`, which {lit}`returnsRows` unfolds to), or the check of a query
({lit}`Sql.check`). The execution rules apply to these goals. -/
def isQueryRun (target : Expr) : Bool :=
  target.isAppOf ``Belay.Sqlite.Run.returnsResult ||
    (target.isAppOfArity ``Belay.Sqlite.Sql.check 4 && (target.getArg! 1).isAppOf ``Belay.Sqlite.query)

/-- The procedure on one goal; the result is the goals that stay open. A goal that is no claim about the
results of a query, and to which no hint applies backward, is refused with an error. -/
partial def selectGoal (hints : Hints) (fuel : Nat) (goal : MVarId) (recognized : Bool := false) :
    TacticM (List MVarId) := do
  let (_, goal) ← goal.intros
  let target ← goal.withContext do whnfR (← instantiateMVars (← goal.getType))
  let isRun := isQueryRun target
  let recognized := recognized || isRun || (← aboutQuery goal)
  let phase := if isRun then "execution" else "result"
  if fuel == 0 then
    explain goal phase exhausted
    return [goal]
  let phases := if isRun then [SelectPhase.execution] else []
  let mut refused : Option (MessageData × Expr) := none
  for rule in ← candidates hints phases do
    let some term ← goal.withContext (ruleTerm rule) | continue
    match ← applyBackward hints goal term with
    | .ok next => return ← selectGoal hints (fuel - 1) next true
    | .error (.premise type) =>
      if refused.isNone then refused := some ((match rule with | .inl name => m!"{name}" | .inr hint => m!"{hint}"), type)
    | .error .noMatch => pure ()
  unless recognized || refused.isSome do throwError unknownShape
  let (goal, ended) ← saturate hints fuel {} goal
  if ← finishLeaf hints goal then return []
  match refused with
  | some (rule, type) =>
    explain goal phase m!"the rule {rule} matches, but its premise{indentExpr type}\nis not proved."
  | none =>
    if ended then explain goal "result" exhausted
    else if isRun then explain goal "execution" m!"no execution rule matches the run, and no hint applies."
    else
      explain goal "result" m!"the facts that the rules give do not prove the goal. Prove it, or pass a rule or a \
        fact as a hint."
  return [goal]

/-- Run the procedure on the main goal; the goals that stay open replace it. -/
@[tactic sqlSelect] def evalSqlSelect : Tactic := fun written => do
  let hints : Hints := match written with
    | `(tactic| sql_select [$hints,*]) => hints.getElems
    | _ => #[]
  let goal ← getMainGoal
  replaceMainGoal (← selectGoal hints selectFuel goal)

end Belay.Sqlite.Select
