import Belay.Sqlite.Programs.Claims.RunResults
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

/-- The screen of a successful-result claim decides listed results and rejects a run with
no value or without exactly one result output. A permitted sample that fails the property refutes
the claim. A sample that passes leaves the screen undecided.
Proof sketch: inspect the value and outputs, then use the decision of the row property
for each listed result or the sample admitted by {name}`Run.sampled`. -/
instance SufficientTest.returnsResult {α : Type} (run : Run α)
    (property : Model.Bags.Ranked (List Value) → Prop) [DecidablePred property] :
    SufficientTest (run.returnsResult property) := by
  unfold Run.returnsResult
  refine @SufficientTest.and _ _ (SufficientTest.ofDecidable (run.value.isSome = true)) ?_
  cases outputs : run.outputs with
  | nil => exact SufficientTest.ofDecidable False
  | cons first rest =>
    cases rest with
    | cons _ _ => exact SufficientTest.ofDecidable False
    | nil =>
      cases first with
      | rows r => exact SufficientTest.ofDecidable (property r)
      | oneOf rs => exact SufficientTest.ofDecidable (rs ≠ [] ∧ ∀ r ∈ rs, property r)
      | permitted r =>
        if passes : property r then exact ⟨.undecided, by simp, by simp⟩
        else exact ⟨.fails, by simp, fun _ all =>
          passes (all r (run.sampled r (by rw [outputs]; rfl)))⟩
      | done _ | error _ | unmodeled _ => exact SufficientTest.ofDecidable False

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

/-- The outcome of a claim with a premise that the rest of the claim uses: the outcome of the rest,
with the proof of the premise, when the test of the premise holds; holds when the test of the
premise fails; else undecided. A premise that the rest does not use goes through
{name}`TestOutcome.implies` instead, which also uses the outcome of the rest when the premise is
undecided. -/
def screenPremise (premise : Prop) [test : SufficientTest premise]
    (rest : premise → TestOutcome) : TestOutcome :=
  if passes : test.outcome = .holds then rest (test.holds_of_outcome passes)
  else if test.outcome = .fails then .holds else .undecided

/-- The term of the outcome of the compiled test of a proposition
({name}`SufficientTest.outcome`). -/
def outcomeTerm (proposition : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``SufficientTest.outcome) proposition (← testOf proposition)

/-- The {name}`TestOutcome` term of a screen for a proposition, as {lit}`contradictAt` refutes it.
A premise goes through its compiled test: through {name}`TestOutcome.implies` when the rest does
not use its proof, else through {name}`screenPremise`, so that later binders can use the proof.
An input comes from the selector. A conclusion gives the outcome of its compiled test
({name}`SufficientTest.outcome`). The compiled tests replace the decisions of programs, which
are not compiled ({name}`SufficientTest.check`). An equivalence of programs compares its actual
runs ({name}`refuteByActualRun?`): fails when they differ, else holds. Holds here means that
the screen proposes nothing: the actual runs are its only test of such a relation, with a
decided premise too, and equal actual runs alone give no evidence that a step has permitted
results. The fuel bounds the binders. -/
def screenBody (choose : Name → Expr → MetaM Expr) : Nat → Expr → MetaM Expr
  | 0, _ => throwError "the claim has more binders than the screen follows"
  | fuel + 1, proposition => do
    if !proposition.isForall then
      try return ← outcomeTerm proposition catch _ => pure ()
      if programRelationNames.any proposition.getAppFn.isConstOf then
        return ← withLocalDeclD `claimed proposition fun claimed => do
          let actual ← mkAppM ``observationProfile_actual #[claimed]
          let some (_, left, right) := (← inferType actual).eq?
            | throwError "the actual runs of this relation cannot be compared"
          if left.containsFVar claimed.fvarId! || right.containsFVar claimed.fvarId! then
            throwError "the actual runs of this relation cannot be compared"
          let differ ← differenceTerm actualRunNesting left right
          mkAppM ``cond #[differ, mkConst ``TestOutcome.fails, mkConst ``TestOutcome.holds]
    match ← whnf proposition with
    | .forallE name domain body _ =>
      if ← isProp domain then
        let (premise, test) ← try pure (domain, ← testOf domain)
          catch _ => do let unfolded ← whnf domain; pure (unfolded, ← testOf unfolded)
        if !body.hasLooseBVar 0 then
          return mkApp2 (mkConst ``TestOutcome.implies) (mkApp2 (mkConst ``SufficientTest.outcome)
            premise test) (← screenBody choose fuel body)
        let rest ← withLocalDeclD name premise fun proof => do
          mkLambdaFVars #[proof] (← screenBody choose fuel (body.instantiate1 proof))
        return mkApp3 (mkConst ``screenPremise) premise test rest
      else screenBody choose fuel (body.instantiate1 (← choose name domain))
    | conclusion => outcomeTerm conclusion

/-- The closed term of the outcome of a claim at a database and a value ({name}`screenBody`), for
the environment and the supplied named inputs of the check. A database binder gets the screen's
database, a context the initial context of that database and the environment, and a
{name}`Value` binder without a supplied value the screen's value. Another binder without a
supplied value has no screen. -/
def screenTerm (proposition environment : Expr) (named : Array (Name × Expr)) (fuel : Nat := 64) :
    MetaM Expr :=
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
      let body ← instantiateMVars (← screenBody choose fuel proposition)
      mkLambdaFVars #[database, value] body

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
