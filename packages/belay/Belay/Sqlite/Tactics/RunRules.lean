import Lean.Meta.Tactic.Split
import Belay.Sqlite.Tactics.RunShape
import Belay.Sqlite.Tactics.Attributes
import Belay.Sqlite.Claims.SelectExecutionLaws

set_option doc.verso true

/-! The path of {lit}`sql_run` through the kind rules (statement rule pilot). A kind rule of the model is a theorem
in the simp set {lit}`step_rule` that gives the step of every statement of its kind. The tactic applies
{lit}`Sql.check_send_of_rule` with the first kind rule whose resolution premise the hints close, and splits the
step that the rule gives on its cases. A hint that rewrites the subject of a match to one pattern, such as the
table at a position, selects that case instead of a split. The path has no table of kinds: a new kind rule in the set is used without
a change here. A wrong rule only makes the application fail, so the path cannot prove a false goal. -/

namespace Belay.Sqlite.Run
open Lean Meta Elab Tactic

/-- The names of the kind rules: the theorems in the simp set {lit}`step_rule`, in the order of their names. An
entry of the set that is no declaration, such as a local hypothesis, is no kind rule. -/
def kindRuleNames : CoreM (List Name) := do
  let some extension ← getSimpExtension? `step_rule | return []
  let theorems ← extension.getTheorems
  let names := theorems.lemmaNames.fold (init := []) fun names origin =>
    match origin with
    | .decl name .. => name :: names
    | .fvar _ | .stx .. | .other _ => names
  return names.toArray.qsort (·.lt ·) |>.toList

/-- Apply the theorem to the goal and return the new goals, each tagged with the name of its premise. The goal loses
its tag first, so that the tags of the new goals are the names alone. Unlike a named hole of {lit}`refine`, a tag
can repeat, so the tactic can apply the theorem to many statements of one program. -/
def applyTagged (goal : MVarId) (theorem_ : Name) : MetaM (List MVarId) := do
  goal.setTag .anonymous
  goal.apply (← mkConstWithFreshMVarLevels theorem_)

/-- The new goals whose tag is the name. The comparison ignores macro scopes, because a tag made from the name of a
premise can carry them, and the callers know only the name. -/
def taggedGoals (goals : List MVarId) (name : Name) : MetaM (List MVarId) :=
  goals.filterM fun new => return (← new.getTag).eraseMacroScopes == name

/-- The goal {lit}`RunStep.Continuing property result` with the match {lit}`result` reduced by a hint: the first
hint that rewrites the goal so that the match takes one alternative, for example an equation that gives the table
at a position. A rewrite that leaves a premise of the hint open is not used. The result is {lean}`none`, and the
goal is unchanged, when no hint does this. -/
def reduceMatchByHint (hints : Hints) (goal : MVarId) : TacticM (Option MVarId) := goal.withContext do
  for hint in hints do
    let saved ← Tactic.saveState
    try
      setGoals [goal]
      evalTactic (← `(tactic| rewrite (config := { transparency := .default }) [$hint:term]))
      let [rewritten] ← getGoals | throwError "sql_run: the hint leaves a premise open"
      let target ← instantiateMVars (← rewritten.getType)
      if let .reduced alternative ← reduceMatcher? target.appArg! then
        return some (← rewritten.replaceTargetDefEq (mkApp target.appFn! alternative.headBeta))
    catch _ => pure ()
    saved.restore
  return none

/-- Split a goal {lit}`RunStep.Continuing property result` on the cases of {lit}`result`, after the local
definitions and the annotations of the goal are removed: a condition with {name}`Model.RunStep.continuing_ite`,
and a pattern match by the hints ({name}`reduceMatchByHint`) or else by its splitter. A case that ends the run
requires nothing and is closed. A case that continues with an output that is no choice and with no further
execution becomes, through {name}`Sql.sendReached_single`, the post at the reached context, with the hypothesis
{lit}`valid` on the reached connection; its tag is {lit}`failure` for an error output and {lit}`success` for any
other output. For a choice or further executions the post is entered with the execution, its membership and validity,
and the selected output with its choice hypothesis. -/
partial def ruleCases (hints : Hints) (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let target ← zetaReduce (← instantiateMVars (← goal.getType))
  let target ← Meta.transform target (pre := fun e => return if e.isMData then .visit e.consumeMData else .continue)
  let goal ← goal.replaceTargetDefEq target
  unless target.isAppOfArity ``Model.RunStep.Continuing 2 do return [goal]
  let result := target.appArg!
  if result.isAppOfArity ``ite 5 then
    let goals ← applyTagged goal ``Model.RunStep.continuing_ite
    let mut cases := []
    for side in (← taggedGoals goals `whenYes) ++ (← taggedGoals goals `whenNo) do
      let (_, side) ← side.intro `condition
      cases := cases ++ (← ruleCases hints side)
    return cases
  if result.isAppOf ``Model.RunStep.ended then
    setGoals [goal]
    evalTactic (← `(tactic| exact trivial))
    return []
  if result.isAppOfArity ``Model.RunStep.continued 3 then
    let output := result.getArg! 0
    let saved ← Tactic.saveState
    try
      let goals ← applyTagged goal ``Sql.sendReached_single
      let ([plain], [holds]) := (← taggedGoals goals `plain, ← taggedGoals goals `holds)
        | throwError "sql_run: the case of the kind rule has other premises"
      setGoals (plain :: (← taggedGoals goals `listed))
      evalTactic (← `(tactic| all_goals (intro _ same; cases same)))
      unless (← getGoals).isEmpty do
        throwError "sql_run: the output can be a choice between results or a permitted result"
      let (_, leaf) ← holds.intro `valid
      setGoals [leaf]
      evalTactic (← `(tactic| dsimp only [Reply.Checked]))
      let leaf ← getMainGoal
      leaf.setTag (if output.isAppOf ``Model.Output.error then `failure else `success)
      return [leaf]
    catch _ =>
      saved.restore
      let [holds] ← applyTagged goal ``Sql.sendReached_each
        | throwError "sql_run: expected an obligation for each execution"
      setGoals [holds]
      evalTactic (← `(tactic|
        (intro execution member
         try (simp only [Model.RunStep.executions, List.mem_singleton] at member; subst execution)
         intro valid selected choice)))
      let leaf ← getMainGoal
      leaf.setTag `reached
      return [leaf]
  if (← isMatcherApp result) then
    if let .reduced alternative ← reduceMatcher? result then
      return ← ruleCases hints (← goal.replaceTargetDefEq (mkApp target.appFn! alternative.headBeta))
    if let some reduced ← reduceMatchByHint hints goal then return ← ruleCases hints reduced
    let cases ← Split.splitMatch goal result
    return (← cases.mapM (ruleCases hints)).flatten
  return [goal]

/-- Apply the common send bridge once, then look for a registered rule whose resolution
is witnessed. A resolution inferred without specifying a kind is tried first. If it
does not select a rule, the hints can still elaborate against each rule's own premise.
Successful applications return the unresolved premises and continuing cases. An
unsuccessful search restores the original goal. -/
def applyKindRule (hints : Hints) (goal : MVarId) : TacticM (Option (List MVarId × List MVarId)) := do
  let initial ← Tactic.saveState
  let goals ← try applyTagged goal ``Sql.check_send_of_rule catch _ =>
    initial.restore
    return none
  let tagged := taggedGoals goals
  let some equation := (← tagged `rule).head? |
    initial.restore
    return none
  let known ← hintedResolution hints equation
  let names ← kindRuleNames
  for witness in (known.toList.map some ++ [none]) do
    for rule in names do
      let saved ← Tactic.saveState
      try
        let ruleGoals ← applyTagged equation rule
        let some found ← resolutionPremise ruleGoals
          | throwError "sql_run: the kind rule {rule} has no resolution premise"
        if let some proof := witness then
          unless ← isDefEq (← found.getType) (← inferType proof) do throwError "sql_run: the resolved statement differs"
          found.assign proof
        else
          unless ← closeSide hints `found found do throwError "sql_run: no hint closes the resolution for {rule}"
        let ruleProof ← instantiateMVars (mkMVar equation)
        let foundProof ← instantiateMVars (mkMVar found)
        let validPremises ← tagged `valid
        let modeledPremises ← tagged `modeled
        let reachedPremises ← tagged `reached
        let mut open_ := []
        for premise in validPremises do
          unless ← closeSide hints `valid premise do open_ := open_ ++ [premise]
        let validProof := (validPremises.head?.map mkMVar).getD (mkConst ``True.intro)
        for premise in modeledPremises do
          open_ := open_ ++ (← closeModeled hints ruleProof foundProof validProof premise)
        let mut cases := []
        for reached in reachedPremises do cases := cases ++ (← ruleCases hints reached)
        let handled := [equation, found] ++ validPremises ++ modeledPremises ++ reachedPremises
        let others ← (goals ++ ruleGoals).filterM fun new => return !handled.contains new && !(← new.isAssigned)
        return some (others ++ open_, cases)
      catch _ => saved.restore
  initial.restore
  return none

end Belay.Sqlite.Run

/-! After the send rule exposes a plain DELETE step, this scoped tactic discharges its coverage
check using the step equation, the target table, and facts about the filter. -/

namespace Belay.Sqlite.Run.DeleteCoverage
open Belay.Sqlite.Model
open PlainDeleteCoverage Resolved.CallSafety
open Lean Meta Elab Tactic

-- Default row facts for table projections and function calls. Callers can add local facts.
attribute [delete_row_fact] inProjection scalarSucceeds jsonSucceeds pathsOfExtraction

/-- Decompose a filter into argument and call checks. Apply user facts at each call. -/
private def solveDeleteCalls : TacticM (TSyntax `tactic) := `(tactic|
  (apply filterSafe
   repeat' first
     | assumption
     | exact succeedsOk _
     | rfl
     | exact of_decide_eq_true rfl
     | apply compareFault
     | apply consFault
     | apply iifFault
     | apply scalarFault
     | apply jsonFault
     | apply dateFault
     | solve_by_elim (maxDepth := 5) [True.intro] using $(Lean.mkIdent `delete_row_fact):ident
   done))

/-- Close the coverage goal for a plain DELETE with its step equation and target table lookup.
Use after {lit}`sql_run` in the modeled case. Clock and counter facts come from the local context.
Facts tagged {lit}`delete_row_fact` can prove safety for rows that satisfy the supplied premises. -/
scoped elab "cover_delete " rule:term ", " present:term : tactic => do
  evalTactic (← `(tactic|
    (rw [$rule:term]
     try simp only [ExecutionContext.initial, Database.Raw.connection]
     first | rw [timed_without_read (by rfl)] | rw [timed_with_clock (by rfl) (by assumption)]
     simp only
     first | rw [no_counters _ _ (by rfl)] | rw [changes_known (by rfl) (by assumption)]
     simp only [$present:term])))
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let some guard := target.find? (fun e => e.isAppOfArity ``deleteJsonReady 4)
      | throwError "Expected the filter check for a plain DELETE. Check the step equation and target table."
    let test ← Term.exprToSyntax guard
    let calls ← solveDeleteCalls
    evalTactic (← `(tactic|
      (have ready : $test = true := by
         apply ready_of_rows
         intro row member
         first
         | rfl
         | solve_by_elim (maxDepth := 4) using $(Lean.mkIdent `delete_row_fact):ident
         | $calls:tactic
         | rcases List.mem_cons.mp member with empty | stored
           · subst row
             first | rfl | $calls:tactic
           · obtain ⟨r, mem, eq⟩ := List.mem_map.mp stored
             subst row
             $calls:tactic
       simp only [ready]
       rfl)))

end Belay.Sqlite.Run.DeleteCoverage

/-! Use a catalog hint to supply the premises of the existing DELETE step and coverage rules. -/

namespace Belay.Sqlite.Run
open Model Lean Meta Elab Tactic Term
open scoped DeleteCoverage

/-- Resolution on the known catalog identifies the DELETE and its table on the actual database.
The table contains the actual rows at the resolved position. Proof sketch: transport the
resolution by {name}`Database.resolveState_of_catalog` and use {name}`Database.table_of_catalog`. -/
private theorem deleteFacts {db catalog : Database} (schema : db.HasCatalog catalog) (env : Env)
    (stmt : Model.Syntax.Statement) {pos filter subs shape}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState stmt =
      .ok (.delete pos filter [] subs none, (catalog.raw.connection {}).resolveState))
    (table : catalog.raw.catalog.tableAt pos = some shape) :
    resolveStatement runContext (db.raw.connection env.counters).resolveState stmt =
      .ok (.delete pos filter [] subs none, (db.raw.connection env.counters).resolveState) ∧
    db.raw.table pos = some ⟨shape, db.raw.rows.getD pos []⟩ := by
  constructor
  · rwa [Database.resolveState_of_catalog db catalog schema env.counters]
  · exact (Database.table_of_catalog schema table).1

/-- Use a supplied catalog to resolve a plain DELETE at a fresh connection. Apply the
registered kind rule with the derived lookup and try the filter coverage proof. -/
def catalogDelete? (hints : Hints) (goal : MVarId) (script : Expr) :
    TacticM (Option (List MVarId × List MVarId)) := goal.withContext do
  let target ← whnfR (← goal.getType)
  let ctx := target.appArg!
  unless ctx.isAppOfArity ``ExecutionContext.initial 2 do return none
  let env ← exprToSyntax ctx.appArg!
  let sql ← exprToSyntax script
  for hint in hints do
    let saved ← Tactic.saveState
    try
      setGoals [goal]
      withoutRecover <| Term.withoutErrToSorry <| evalTactic (← `(tactic|
        (have names := Database.resolveState_of_catalog _ _ $hint ($env).counters
         obtain ⟨found, present⟩ := deleteFacts $hint $env (($sql).statements[0]'(by decide)).1
           (by rfl) (by rfl))))
      let prepared ← getMainGoal
      let some (pending, cases) ← applyKindRule (#[← `(found), ← `(present)] ++ hints) prepared
        | throwError "Expected the plain DELETE rule."
      let mut remaining := []
      for premise in pending do
        setGoals [premise]
        let rule := mkIdent `rule
        if (← premise.getTag).eraseMacroScopes == `modeled then
          evalTactic (← `(tactic| try (cover_delete $rule, present)))
        remaining := remaining ++ (← getGoals)
      return some (remaining, cases)
    catch _ => saved.restore
  return none

end Belay.Sqlite.Run
