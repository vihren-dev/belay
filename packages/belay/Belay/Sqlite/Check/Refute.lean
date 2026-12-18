import Belay.Sqlite.Check.Inputs

set_option doc.verso true

namespace Belay.Sqlite

open Lean Elab Tactic Meta Check

/-- Refute a universal claim with a supplied database and optional named inputs.
For example, {lit}`sql_refute (db := Database.empty)` refutes a claim that every
database contains a row in a named table. An input {lit}`(env := environment)` supplies
an execution environment; {lit}`(input env := value)` instead selects a quantified
binder named env. Other one-word names still match quantified binders.
Every precondition and the final refutation are checked, rather than assumed. -/
syntax (name := sqlRefuteWitness) "sql_refute" "(" ident ":=" term ")"
  sqlCheckInput* : tactic

/-- Elaborate witness inputs without Lean's error-to-sorry recovery. The certification
boundary checks the resulting terms again, including dependencies of named constants. -/
private def witnessInput (stx : Syntax) (expected : Option Expr := none) : TacticM Expr :=
  Term.withoutErrToSorry do
    let value ← Term.elabTerm stx expected
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value

/-- Apply the explicit witness selector to a negated proposition and assign only its
certified proof. Incorrect inputs leave the original goal unproved. -/
@[tactic sqlRefuteWitness]
def elabSqlRefuteWitness : Tactic := fun stx => do
  let `(tactic| sql_refute ($databaseName:ident := $database) $inputs:sqlCheckInput*) := stx
    | throwUnsupportedSyntax
  unless databaseName.getId == `db do
    throwErrorAt databaseName "the first sql_refute input must be (db := database)"
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some proposition := target.not? | throwError "sql_refute expects a goal of the form ¬ P"
    let mut witness : Check.Witness := { database := ← witnessInput database (some (mkConst ``Database)) }
    for entry in inputs do
      match entry with
      | `(sqlCheckInput| ($name:ident := $value)) =>
        if name.getId == `env then
          witness := { witness with environment := ← witnessInput value (some (mkConst ``Env)) }
        else
          witness := { witness with named := witness.named.push (name.getId, ← witnessInput value) }
      | `(sqlCheckInput| ($kind:ident $name:ident := $value)) =>
        unless kind.getId == `input do throwErrorAt kind "expected (input name := value)"
        witness := { witness with named := witness.named.push (name.getId, ← witnessInput value) }
      | _ => throwUnsupportedSyntax
    let proof ← Check.refuteWitness proposition witness
    goal.assign proof
  replaceMainGoal []

/-! The searched refutation tactic uses the same bounded operation as the command.
The explicit witness tactic remains a separate primitive for caller-selected evidence. -/

open Lean Elab Tactic Meta

/-- In a goal {lit}`¬ P`, search for a checked refutation using the same options and inputs
as {lit}`#sql_check`. Optional {lit}`with (db := database)` supplies an ordered candidate;
{lit}`(schema := database)`, {lit}`(env := environment)` and {lit}`(input name := value)`
guide inference. Unknown or a proved original proposition leaves the goal unproved.
The explicit {lit}`sql_refute (db := database)` primitive remains available without search. -/
syntax (name := sqlRefuteSearch) "sql_refute" (" with " sqlCheckInput+)? : tactic

/-- Assign only the shared checker's certified refutation of the original negated goal. -/
@[tactic sqlRefuteSearch]
def elabSqlRefuteSearch : Tactic := fun stx => do
  let `(tactic| sql_refute $[with $inputs:sqlCheckInput*]?) := stx
    | throwUnsupportedSyntax
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some proposition := target.not?
      | throwError "sql_refute expects a goal of the form ¬ P"
    let outcome ← Check.configuredCheck proposition (inputs.getD #[])
    match outcome.result with
    | .refuted _ proof => goal.assign proof
    | .proved _ => throwError "SQL check proved the original proposition; no refutation is available"
    | .unknown => throwError "SQL check found no certified replayable counterexample within the budget; supply a witness or increase the search bounds"
  replaceMainGoal []

end Belay.Sqlite
