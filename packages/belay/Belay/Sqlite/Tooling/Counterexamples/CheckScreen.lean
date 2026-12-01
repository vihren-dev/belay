import Belay.Sqlite.Tooling.Counterexamples.CounterexampleWitness
import Belay.Sqlite.Tooling.Counterexamples.CheckCompiled
import Belay.Sqlite.Tooling.Counterexamples.SampleShrink
import Belay.Sqlite.Tooling.Counterexamples.SufficientTest

set_option doc.verso true

/-! The compiled screen of a claim. The search runs it on many candidate databases and certifies
only the candidates that it accepts. The screen only proposes: certification in the kernel
decides each result, so a wrong screen can waste time or miss a counterexample, and cannot give
a wrong result. -/

namespace Belay.Sqlite.Check

open Lean Meta Elab Term

/-- A screen: true when a database and a value of the value pool, with the other inputs of the
check, satisfy every premise of the claim and falsify its conclusion. The value goes to each
quantified {name}`Value` input that has no supplied value. -/
abbrev Screen := Database → Value → Bool

/-- A Boolean term that is true when two values differ in a decidable field, as
{name}`refuteDifference` finds such a field: the inequality when it is decidable, else any field
of a structure, to the given depth. It throws when no field is decidable. -/
def differenceTerm : Nat → Expr → Expr → MetaM Expr
  | 0, _, _ => throwError "the values do not differ in a decidable field within the nesting limit"
  | depth + 1, left, right => do
    try return ← mkDecide (mkNot (← mkEq left right)) catch _ => pure ()
    let type ← whnf (← inferType left)
    let some structureName := type.getAppFn.constName?
      | throwError "the values have no decision procedure and are no structure"
    unless isStructure (← getEnv) structureName do
      throwError "the values have no decision procedure and are no structure"
    let mut parts := #[]
    for field in getStructureFields (← getEnv) structureName do
      try parts := parts.push (← differenceTerm depth (← mkProjection left field) (← mkProjection right field))
      catch _ => pure ()
    let some first := parts[0]? | throwError "the values do not differ in a decidable field"
    parts[1:].foldlM (fun found part => mkAppM ``or #[found, part]) first

/-- The compiled test of a proposition ({name}`SufficientTest`). -/
def testOf (proposition : Expr) : MetaM Expr :=
  synthInstance (mkApp (mkConst ``SufficientTest) proposition)

/-- The Boolean term that is true when the compiled test of a proposition is false and its runs
list their results ({name}`SufficientTest.refutable`), or, with {lit}`undecided`, when the test is
false at a run that reaches a permitted output ({name}`SufficientTest.undecided`). -/
def refutableTerm (undecided : Bool) (proposition : Expr) : MetaM Expr := do
  let screen := if undecided then ``SufficientTest.undecided else ``SufficientTest.refutable
  return mkApp2 (mkConst screen) proposition (← testOf proposition)

/-- The Boolean term of a screen for a proposition, as {lit}`contradictAt` refutes it: a premise
goes through its compiled test ({name}`SufficientTest.screenPremise`), so that later binders can
use its proof; an input comes from the selector; the test of the conclusion must be false
({name}`SufficientTest.refutable`). The compiled tests replace the decisions of programs, which
are not compiled ({name}`SufficientTest.check`). An equivalence of programs compares its actual
runs ({name}`refuteByActualRun?`). The fuel bounds the binders. With {lit}`undecided`, the
conclusion is the screen of a test that cannot decide ({name}`SufficientTest.undecided`), which is
false for an equivalence of programs. -/
def screenBody (choose : Name → Expr → MetaM Expr) (undecided : Bool) : Nat → Expr → MetaM Expr
  | 0, _ => throwError "the claim has more binders than the screen follows"
  | fuel + 1, proposition => do
    if !proposition.isForall then
      try return ← refutableTerm undecided proposition catch _ => pure ()
      if programRelationNames.any proposition.getAppFn.isConstOf then
        if undecided then return mkConst ``false
        return ← withLocalDeclD `claimed proposition fun claimed => do
          let actual ← mkAppM ``observationProfile_actual #[claimed]
          let some (_, left, right) := (← inferType actual).eq?
            | throwError "the actual runs of this relation cannot be compared"
          if left.containsFVar claimed.fvarId! || right.containsFVar claimed.fvarId! then
            throwError "the actual runs of this relation cannot be compared"
          differenceTerm actualRunNesting left right
    match ← whnf proposition with
    | .forallE name domain body _ =>
      if ← isProp domain then
        let (premise, test) ← try pure (domain, ← testOf domain)
          catch _ => do let unfolded ← whnf domain; pure (unfolded, ← testOf unfolded)
        let accepted ← withLocalDeclD name premise fun proof => do
          mkLambdaFVars #[proof] (← screenBody choose undecided fuel (body.instantiate1 proof))
        return mkApp3 (mkConst ``SufficientTest.screenPremise) premise test accepted
      else screenBody choose undecided fuel (body.instantiate1 (← choose name domain))
    | conclusion => refutableTerm undecided conclusion

/-- The closed term of the screen ({name}`Screen`) of a claim, for the environment and the
supplied named inputs of the check. A database binder gets the screen's database, a context the
initial context of that database and the environment, and a {name}`Value` binder without a
supplied value the screen's value. Another binder without a supplied value has no screen. With
{lit}`undecided`, the screen accepts the databases at which the test of the conclusion cannot
decide ({name}`screenBody`). -/
def screenTerm (proposition environment : Expr) (named : Array (Name × Expr)) (fuel : Nat := 64)
    (undecided : Bool := false) : MetaM Expr :=
  withLocalDeclD `database (mkConst ``Database) fun database =>
    withLocalDeclD `value (mkConst ``Value) fun value => do
      let choose (name : Name) (type : Expr) : MetaM Expr := do
        if let some (_, input) := named.find? (·.1 == name) then return input
        if ← isDefEq type (mkConst ``Database) then return database
        if ← isDefEq type (mkConst ``Env) then return environment
        if ← isDefEq type (mkConst ``ExecutionContext) then
          return mkApp2 (mkConst ``ExecutionContext.initial) database environment
        if ← isDefEq type (mkConst ``Value) then return value
        throwError "the screen has no input for {name} : {type}"
      let body ← instantiateMVars (← screenBody choose undecided fuel proposition)
      mkLambdaFVars #[database, value] body

/-- Build and compile the screen of a claim ({name}`screenTerm`), after the closure check of
compiled code ({name}`checkCompiledClosure`). It throws when the claim has no screen. -/
def compileScreen (proposition environment : Expr) (named : Array (Name × Expr)) : TermElabM Screen := do
  let term ← screenTerm proposition environment named
  checkCompiledClosure term
  let type ← mkArrow (Lean.mkConst ``Database) (← mkArrow (Lean.mkConst ``Value) (Lean.mkConst ``Bool))
  compileTerm Screen type term

/-- Shrink a database with the screen: at most {lit}`steps` times, replace it with the first
shrink proposal ({name}`Sampling.shrinkDatabase`) that the screen accepts with the value. The
result is the database itself when no proposal is accepted. It is only a proposal: the checker
certifies the result once in the kernel. -/
def shrinkScreened (screen : Screen) (value : Value) : (steps : Nat) → Database → Database
  | 0, database => database
  | steps + 1, database =>
    match (Sampling.shrinkDatabase database).find? (screen · value) with
    | some smaller => shrinkScreened screen value steps smaller
    | none => database

end Belay.Sqlite.Check
