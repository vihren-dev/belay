import Belay.Sqlite.Tooling.Counterexamples.CounterexampleActual
import Belay.Sqlite.Tooling.SqlCommands.DbBang
import Belay.Sqlite.Programs.Claims.ProgramTests

set_option doc.verso true

namespace Belay.Sqlite.Check

open Lean Meta

/-- The default complete environment for candidate search: a fixed 2025-01-01 clock and
new-connection counters. This is a candidate, not a restriction on {name}`Succeeds`.
Supply another {name}`Env` to check a different environment. -/
def candidateEnvironment : Env :=
  { Env.atTime 212602449600000 with counters := Counters.newConnection }

/-- Concrete terms supplied to witness search. Named inputs match quantified binder names;
the database and environment also match their types. A caller can instead supply any
selector directly to {lit}`refuteWith`, including witnesses of other Lean types. -/
structure Witness where
  /-- The database term, for example the elaboration of {lit}`db! "CREATE TABLE t(a)"`. -/
  database : Expr
  /-- An environment candidate. Use the default for a fixed clock and zero counters.
  Refutation checks the claim's domain premises, including completeness when required. -/
  environment : Expr := mkConst ``candidateEnvironment
  /-- Explicit inputs by quantified binder name, for example the value of {lit}`:amount`. -/
  named : Array (Name × Expr) := #[]
  /-- The value of {lit}`database` when the checker generated it from that value, so that replay
  and text use it and do not evaluate the term again. Use none for a supplied term: then the
  checker evaluates the term with compiled code and checks the result in the kernel. -/
  value : Option Database := none

/-- Choose a supplied named input, database, environment or context for a quantified binder.
A context is the initial context of the witness's database and environment: a claim for every
context is refuted by one context, and the initial one needs no other input.
An unassigned binder is an error, rather than an assumed value. Named inputs take priority,
so a claim with several databases can supply a different term for each binder. -/
def Witness.choose (witness : Witness) (name : Name) (type : Expr) : MetaM Expr := do
  if let some (_, value) := witness.named.find? (·.1 == name) then return value
  if ← isDefEq type (mkConst ``Database) then return witness.database
  if ← isDefEq type (mkConst ``Env) then return witness.environment
  if ← isDefEq type (mkConst ``ExecutionContext) then
    return mkApp2 (mkConst ``ExecutionContext.initial) witness.database witness.environment
  throwError "no SQL witness input for {name} : {type}; supply it by name"

/-- Find the compiled test of a proposition. Inspect named claims one definition at a time
so their query predicates retain the instances that supply their tests. -/
def testOf (proposition : Expr) (fuel : Nat := 8) : MetaM Expr := do
  try synthInstance (mkApp (mkConst ``SufficientTest) proposition)
  catch error =>
    match fuel with
    | 0 => throw error
    | fuel + 1 =>
      let some body ← unfoldDefinition? proposition | throw error
      testOf body fuel

/-- A certified proof that the compiled test of a proposition ({name}`SufficientTest`) has the
given outcome. The kernel computes the outcome. A proposition without a test, or with another
outcome, throws. -/
private def outcomeCertified (proposition : Expr) (outcome : Name) (excluded : Array Name)
    (excludedLocals : Array FVarId) : MetaM (Expr × Expr) := do
  let test ← testOf proposition
  let computed := mkApp2 (mkConst ``SufficientTest.outcome) proposition test
  let equal ← mkEq computed (mkConst outcome)
  return (test, ← decideCertified equal excluded excludedLocals)

/-- A certified proof of a premise: its decision, or else its compiled test with the outcome
{name}`TestOutcome.holds` ({name}`SufficientTest.holds_of_outcome`). The test proves premises
about programs whose decision is not compiled, as the screen reads them. -/
private def premiseCertified (premise : Expr) (excluded : Array Name)
    (excludedLocals : Array FVarId) : MetaM Expr := do
  try return ← decideCertified premise excluded excludedLocals catch _ => pure ()
  let (test, holds) ← outcomeCertified premise ``TestOutcome.holds excluded excludedLocals
  return mkApp3 (mkConst ``SufficientTest.holds_of_outcome) premise test holds

/-- A certified contradiction from a claimed conclusion: the decision of its negation, or else
its compiled test with the outcome {name}`TestOutcome.fails`
({name}`SufficientTest.false_of_outcome`). The test refutes a conjunction with a false part
also when the decision of another part is not compiled, in each order of the parts. -/
private def conclusionRefuted (claimed proposition : Expr) (excluded : Array Name)
    (excludedLocals : Array FVarId) : MetaM Expr := do
  try return mkApp (← decideCertified (mkNot proposition) excluded excludedLocals) claimed
  catch _ => pure ()
  let (test, fails) ← outcomeCertified proposition ``TestOutcome.fails excluded excludedLocals
  return mkApp4 (mkConst ``SufficientTest.false_of_outcome) proposition test fails claimed

/-- Apply a claimed universal fact to concrete inputs and checked preconditions until a
false conclusion is reached. The fuel bounds the number of binders traversed.
This helper creates no evidence from sampling: each precondition passes
{name}`premiseCertified`, and each false conclusion passes {name}`conclusionRefuted` or, for an
equivalence of programs, the comparison of its actual runs ({name}`refuteByActualRun?`). The
kernel checks each of them. -/
private def contradictAt (choose : Name → Expr → MetaM Expr) (excluded : Array Name)
    (excludedLocals : Array FVarId) :
    Nat → Expr → MetaM Expr
  | 0, _ => throwError "SQL witness exhausted its binder budget"
  | fuel + 1, claimed => do
    let proposition ← inferType claimed
    -- Use a fixed-state decision instance before unfolding its interpreter in the elaborator.
    if !proposition.isForall then
      try
        return ← conclusionRefuted claimed proposition excluded excludedLocals
      catch _ => pure ()
      if let some refutation ←
          (try refuteByActualRun? claimed excluded excludedLocals catch _ => pure none) then
        return refutation
    match ← whnf proposition with
    | .forallE name domain _ _ =>
      let input ← if ← isProp domain then premiseCertified domain excluded excludedLocals
        else choose name domain
      checkWithKernel input
      contradictAt choose excluded excludedLocals fuel (mkApp claimed input)
    | _ => conclusionRefuted claimed proposition excluded excludedLocals

/-- Refute a proposition by instantiating its universal binders with a caller's selector.
Every implication premise must be certified true at those inputs. Its decision certifies it.
When the decision cannot, its compiled test must have the certified outcome
{name}`TestOutcome.holds`. The resulting conclusion must be certified false. The decision of
its negation certifies that. When the decision cannot, the next attempt is the compiled test of
the conclusion with the certified outcome {name}`TestOutcome.fails`. When that attempt also
gives no certificate, the last attempt applies to the equivalences of programs that
{name}`refuteByActualRun?` supports: it refutes the claim when it certifies a difference
between the two observed values of the claim at the concrete context. The complete refutation is kernel checked and
audited, so unsupported propositions and invalid candidates throw without proving anything.
Use {lit}`refuteWitness` for the database/environment convenience record. -/
def refuteWith (proposition : Expr) (choose : Name → Expr → MetaM Expr)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[])
    (binderBudget : Nat := 64) : MetaM Expr := do
  let proof ← withLocalDeclD `claimed proposition fun claimed => do
    mkLambdaFVars #[claimed] (← contradictAt choose excluded excludedLocals binderBudget claimed)
  certify (mkNot proposition) proof excluded excludedLocals

/-- Check every supplied witness term, including the required database and environment types,
then refute the claim with those inputs.
An invalid or admitted database is rejected even if the particular claim does not use it.
The arbitrary selector primitive {name}`refuteWith` remains available for other inputs. -/
def refuteWitness (proposition : Expr) (witness : Witness)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[])
    (binderBudget : Nat := 64) : MetaM Expr := do
  let inputs := #[witness.database, witness.environment] ++ witness.named.map (·.2)
  auditDependencies inputs excluded excludedLocals
  checkWithKernel (mkApp2 (mkConst ``id [Level.one]) (mkConst ``Database) witness.database)
  checkWithKernel (mkApp2 (mkConst ``id [Level.one]) (mkConst ``Env) witness.environment)
  witness.named.forM (fun (_, input) => checkWithKernel input)
  refuteWith proposition witness.choose excluded excludedLocals binderBudget

end Belay.Sqlite.Check
