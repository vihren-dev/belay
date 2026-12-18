import Belay.Sqlite.Tactics.SelectRules
import Lean.Elab.Tactic

set_option doc.verso true

/-! The tactic {lit}`sql_listed` closes the premise of the execution rules of a query that its
statement has no permitted output: {lit}`query.permittedOn … = none`
({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn`). Such a statement lists the results of
its query, so its output is the list of the results. -/

namespace Belay.Sqlite.Select

/-- Close a goal {lit}`query.permittedOn clock counters parameters database subqueries initial =
none`. The tactic tries, in this order:

* a query without aggregates and without {lit}`DISTINCT`
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_plain`);
* a query that the meaning does not cover
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_not_covered`);
* a query whose certainty tests are true on every source rows: the tactic unfolds the tests with
  {lit}`simp` and the hypotheses of the goal
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listableOn`); for example
  {lit}`count(*)` over any rows;
* a query over a concrete database, by the kernel
  ({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listable`).

The optional list names more {lit}`simp` lemmas, for example the definition of the query:
{lit}`sql_listed [myQuery]`. A query whose tests depend on the rows, for example a
{lit}`DISTINCT` query, needs {name}`Belay.Sqlite.Model.Resolved.Query.listableOn_of_ungrouped`
or another proof. -/
syntax (name := sqlListed) "sql_listed" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sql_listed) => `(tactic| sql_listed [])
  | `(tactic| sql_listed [$extra,*]) => `(tactic| first
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_plain rfl rfl
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_not_covered rfl
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listableOn fun _ _ => by
      simp [*, Belay.Sqlite.Model.Resolved.Query.listableOn,
        Belay.Sqlite.Model.Resolved.Query.groupCalls,
        Belay.Sqlite.Model.Resolved.Query.distinctRecordsCertain,
        Belay.Sqlite.Model.Resolved.Query.headCertain,
        Belay.Sqlite.Model.Resolved.recordsCertain, Belay.Sqlite.Model.Resolved.recordsCertainOf,
        Belay.Sqlite.Model.Resolved.groupRecordCertain,
        Belay.Sqlite.Model.Resolved.groupBlockCertain,
        Belay.Sqlite.Model.Resolved.columnCertain, Belay.Sqlite.Model.Resolved.termCertain,
        Belay.Sqlite.Model.Resolved.havingCertain, Belay.Sqlite.Model.Resolved.callCertain,
        Belay.Sqlite.Model.Resolved.keptEqual, Belay.Sqlite.Model.Resolved.readerCertain,
        Belay.Sqlite.Model.Resolved.Query.groupCallValues, $extra,*]; done
  | exact Belay.Sqlite.Model.Resolved.Query.permittedOn_of_listable (by decide +kernel))

open Lean Meta Elab Tactic

/-- The hints that the user passes: rules and facts, for example a catalog premise {lit}`schema`. -/
abbrev Hints := Array (TSyntax `term)

/-- Run a tactic on one goal. The result is {lean}`true` when the tactic closes the goal; otherwise,
also when the tactic reaches a limit of recursion depth or heartbeats, the state is restored and the
result is {lean}`false`. The list of goals stays as it was. -/
def closesWith (goal : MVarId) (tactic : TSyntax `tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (do
    setGoals [goal]
    withoutRecover (Term.withoutErrToSorry (evalTactic tactic))
    if (← getGoals).isEmpty then
      setGoals saved.tactic.goals
      return true
    saved.restore
    return false) fun _ => do
    saved.restore
    return false

/-- Close a goal with a tactic, and check the proof with the kernel at once, as an auxiliary theorem
that takes the place of the proof. The result is {lean}`false`, with no change, when the tactic fails
or the kernel refuses the proof, for example because its recursion is too deep. A proof that the kernel
cannot check would otherwise fail the whole theorem at its end. A proof with a {lit}`sorry` that
an error of a nested tactic block leaves is refused too: the restored state drops the error
message, so the proof would otherwise depend on {lit}`sorryAx` without a message. A goal whose
type has metavariables keeps the tactic's proof unchecked: the tactic can assign metavariables
that other goals share, such as the statement of a script with a parameter, and a restored state
would lose them. -/
def closesChecked (goal : MVarId) (tactic : TSyntax `tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  let sharesMetavariables := (← instantiateMVars (← goal.getType)).hasMVar
  unless ← closesWith goal tactic do return false
  let type ← instantiateMVars (← goal.getType)
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasSyntheticSorry then
    saved.restore
    return false
  if sharesMetavariables || proof.hasMVar then return true
  saved.restore
  try
    let checked ← goal.withContext (mkAuxTheorem type proof (zetaDelta := true))
    goal.assign checked
    return true
  catch _ =>
    saved.restore
    return false

/-- The term of a rule: a global theorem with fresh universe levels, or an elaborated hint. The result is
{lean}`none`, with no change and no message, for a hint that has no type of its own, such as the
anonymous constructor {lit}`⟨_, rfl⟩`: such a hint only closes premises and goals, whose types it takes. -/
def ruleTerm (rule : Sum Name (TSyntax `term)) : TermElabM (Option Expr) :=
  match rule with
  | .inl name => some <$> mkConstWithFreshMVarLevels name
  | .inr hint => do
    if hint.raw.isIdent then
      if let some name ← (try some <$> realizeGlobalConstNoOverload hint.raw catch _ => pure none) then
        return some (← mkConstWithFreshMVarLevels name)
    -- The elaborator logs some errors, such as a stuck anonymous constructor, and does not throw them.
    let messages ← Core.getMessageLog
    Core.resetMessageLog
    let saved ← saveState
    let term ← try
        Term.withoutErrToSorry do
          let term ← Term.elabTerm hint none
          Term.synthesizeSyntheticMVarsNoPostponing
          pure (some (← instantiateMVars term))
      catch _ => pure none
    let term := if (← Core.getMessageLog).hasErrors then none else term
    if term.isNone then saved.restore
    modifyThe Core.State fun state => { state with messages := messages ++ state.messages }
    return term

/-- Why a rule did not apply: its conclusion or trigger does not match, or one of its premises stays
open, with the type of the premise. -/
inductive Refusal where
  /-- The rule does not match the goal or the hypothesis. -/
  | noMatch
  /-- A premise of the rule stays open. -/
  | premise (type : Expr)

/-- The indexes of the explicit premises of a rule that are propositions. -/
def explicitPremises (arguments : Array Expr) (binders : Array BinderInfo) : MetaM (Array Nat) := do
  let mut found := #[]
  for index in [0:arguments.size] do
    if binders[index]!.isExplicit && (← isProp (← inferType arguments[index]!)) then found := found.push index
  return found

/-! The last step of the procedure of {lit}`sql_select`: closing the goal that stays after the rules,
with the evaluation laws and the facts that the rules give. -/

/-- Run a tactic on one goal. The result is the goals that the tactic leaves, or {lean}`none`, with
no change, when the tactic fails, also at a limit of recursion depth or heartbeats. The list of
goals stays as it was. -/
def runsOn (goal : MVarId) (tactic : TSyntax `tactic) : TacticM (Option (List MVarId)) := do
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (do
    setGoals [goal]
    withoutRecover (Term.withoutErrToSorry (evalTactic tactic))
    let remaining ← getGoals
    setGoals saved.tactic.goals
    return some remaining) fun _ => do
    saved.restore
    return none

/-- Unfold the definition at the head of the goal, for example a predicate of a row that the claim
names, until the head is not a definition of the user's modules. -/
def unfoldHead (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some name := target.getAppFn.constName? | return goal
  let environment ← getEnv
  let some (.defnInfo _) := environment.find? name | return goal
  if (environment.getModuleIdxFor? name).any fun index =>
      let module := environment.header.moduleNames[index.toNat]!
      module.getRoot == `Init || module.getRoot == `Lean || module.getRoot == `Std then
    return goal
  let unfolded ← deltaExpand target (· == name)
  goal.replaceTargetDefEq unfolded

/-- The hints that the simplifier accepts as lemmas in the context of the goal. A hint such as {lit}`rfl`
or {lit}`⟨_, rfl⟩` closes premises, but it is no simp lemma, and the simplifier stops with an error on
the whole set when it gets one. The test elaborates {lit}`simp only [hint]` on a fresh goal
{lean}`True`, which the simplifier closes when it accepts the hint. -/
def simpLemmas (goal : MVarId) (hints : Hints) : TacticM (Array (TSyntax ``Parser.Tactic.simpLemma)) := do
  let mut accepted := #[]
  for hint in hints do
    let lemma ← `(Parser.Tactic.simpLemma| $hint:term)
    let probe ← goal.withContext do return (← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)).mvarId!
    if (← runsOn probe (← `(tactic| simp only [$lemma]))) == some [] then accepted := accepted.push lemma
  return accepted

/-- Close the last goal with a hypothesis if possible. Otherwise unfold its head, then simplify
the goal and the hypotheses with the
evaluation laws and the hints that are simp lemmas ({name}`simpLemmas`), then try {lit}`decide`,
{lit}`omega`, {lit}`assumption` and the default simplifier with the hypotheses as lemmas.
{lit}`assumption` closes a goal that a hypothesis gives up to the unfolding of definitions, for
example a named table shape of the claim against the evaluated shape that a rule gives. The default
simplifier closes a goal that an equation of the facts gives when the simplifier with the evaluation
laws stops at its limits, for example on a large fact of the meaning of a query. If the goal stays
open, a goal that is an existential takes each hypothesis of the witness type as the witness, the
most recent first, and a conjunction is closed part by part, in the simplified context. The
simplifier with the evaluation laws runs once for each goal, because it is the most expensive step.
The result is {lean}`false`, with no change, when the goal stays open. -/
partial def finishLeaf (hints : Hints) (goal : MVarId) : TacticM Bool := do
  if ← closesWith goal (← `(tactic| assumption)) then return true
  let saved ← Tactic.saveState
  let unfolded ← unfoldHead goal
  let lemmas ← simpLemmas unfolded hints
  let unfolded ← match ← runsOn unfolded (← `(tactic| simp_all [sql_select_simp, $lemmas,*])) with
    | some [] => return true
    | some [next] => pure next
    | _ => pure unfolded
  for attempt in #[← `(tactic| decide), ← `(tactic| omega), ← `(tactic| assumption),
      ← `(tactic| simp [*])] do
    if ← closesWith unfolded attempt then return true
  let target ← unfolded.withContext do whnfR (← instantiateMVars (← unfolded.getType))
  if target.isAppOfArity ``Exists 2 then
    let witnessType := target.appFn!.appArg!
    let declarations ← unfolded.withContext do return (← getLCtx).decls.toArray.filterMap id
    for declaration in declarations.reverse do
      if declaration.isImplementationDetail then continue
      let fits ← unfolded.withContext do withNewMCtxDepth (isDefEq declaration.type witnessType)
      if !fits then continue
      let attempt ← Tactic.saveState
      let next ← unfolded.existsIntro (.fvar declaration.fvarId)
      if ← finishLeaf hints next then return true
      attempt.restore
  if target.isAppOfArity ``And 2 then
    let [left, right] ← unfolded.apply (mkConst ``And.intro) | saved.restore; return false
    if (← finishLeaf hints left) && (← finishLeaf hints right) then return true
  saved.restore
  return false

open Lean Meta Elab Tactic

/-- For every list of length {lit}`n + 1`, the list is a first element and a rest of length {lit}`n`. -/
theorem cons_of_length_succ {α : Type} {list : List α} {n : Nat} (length : list.length = n + 1) :
    ∃ head tail, list = head :: tail ∧ tail.length = n := by
  cases list with
  | nil => simp at length
  | cons head tail => exact ⟨head, tail, rfl, by simpa using length⟩

/-- The rules to try on a goal or a fact of the phases: the hints in the given order, then the
registered rules. -/
def candidates (hints : Hints) (phases : List SelectPhase) : TacticM (Array (Sum Name (TSyntax `term))) := do
  return hints.map .inr ++ (← registeredSelectRules phases).map (.inl ·.2)

/-- The key of a rule in the record of applied steps: its name, or the text of a hint. -/
def ruleKey : Sum Name (TSyntax `term) → String
  | .inl name => toString name
  | .inr hint => toString hint.raw.prettyPrint

/-- Report where the procedure stopped and why; the goal stays open. -/
def explain (goal : MVarId) (phase : String) (reason : MessageData) : TacticM Unit :=
  logWarning m!"sql_select stopped in the {phase} phase: {reason} The goal stays open:{indentD (MessageData.ofGoal goal)}"

/-- The number of rule applications in one run of {lit}`sql_select`: the
rules applied backward to the goal and forward to its hypotheses, together. Cyclic rules and hints stop
at this limit. -/
def selectFuel : Nat := 64

/-- The explanation of a goal on which the procedure used all its rule applications ({name}`selectFuel`).
The limit is no evidence that the goal is false. -/
def exhausted : MessageData :=
  m!"the procedure used its limit of {selectFuel} rule applications. Rules or hints that make new goals or \
    facts without end use this limit. This does not show that the goal is false. Pass fewer hints, or \
    prove the goal in steps."

/-- The procedure of {lit}`sql_select` with the given hints, as a sequence of steps of
{lit}`sql_select` on the main goal. -/
syntax (name := sqlSelect) "sql_select" (" [" term,* "]")? : tactic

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
substitution of the member does not change; otherwise the type. So two results that the meaning
of one block permits ({lit}`Resolved.Query.meaningOn`) are two facts. A substitution of a
variable in the type of such a hypothesis changes its fact, and the rules can then apply to it
again. No registered rule gives an equation for the result; the aggregate rule gives one for the
list of the result. -/
def ruleFact (type : Expr) : Expr :=
  match type.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, collection, _]) => collection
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
