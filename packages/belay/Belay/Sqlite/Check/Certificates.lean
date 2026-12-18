import Belay.Sqlite.Program.Database
import Belay.Sqlite.Check.AssertionTests

set_option doc.verso true

/-! The constants that the certificate audit has accepted during one checking operation. A
check certifies many candidates of one claim, and each certificate depends on mostly the same
constants. The audit walks the closure of each constant once for the operation and not once
for each certificate. -/

namespace Belay.Sqlite.Check

open Lean

/-- The accepted constants of one checking operation. The audit uses the record only when its
own exclusions are the same, because a constant is accepted only relative to them. Only
constants of the starting environment are recorded: a speculative attempt can add a constant,
discard it, and a later attempt can add another constant with the same name. -/
structure AuditCache where
  /-- The excluded declarations of the operation. -/
  excluded : Array Name
  /-- The environment at the start of the operation. -/
  environment : Environment
  /-- The constants whose complete closure the audit has accepted. It is a reference, so that an
  accepted constant stays accepted when a failed attempt restores the elaboration state. -/
  accepted : IO.Ref NameSet

instance : Nonempty AuditCache :=
  ⟨{ excluded := #[], environment := Classical.ofNonempty, accepted := Classical.ofNonempty }⟩

/-- The record of the current checking operation, when there is one. The state is local to
the environment branch, so parallel elaboration of other declarations does not see it. -/
initialize auditCacheExtension : EnvExtension (Option AuditCache) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Run an operation with a new record of accepted constants for the exclusions
{name}`AuditCache.excluded`, and restore the previous record afterwards. Use it around one
checking operation; nested operations each get their own record. -/
def withAuditCache [Monad m] [MonadEnv m] [MonadLiftT BaseIO m] [MonadFinally m]
    (excluded : Array Name) (action : m α) : m α := do
  let previous := auditCacheExtension.getState (← getEnv)
  let accepted ← (IO.mkRef {} : BaseIO (IO.Ref NameSet))
  let cache : AuditCache := { excluded, environment := ← getEnv, accepted }
  modifyEnv (auditCacheExtension.setState · (some cache))
  try action
  finally modifyEnv (auditCacheExtension.setState · previous)

/-- The record that applies to an audit with these exclusions, if any. -/
def currentAuditCache (environment : Environment) (excluded : Array Name) : Option AuditCache :=
  (auditCacheExtension.getState environment).filter (·.excluded == excluded)

/-! The trust boundary for SQL checks. Search supplies expressions; this module checks their
types with Lean's kernel and audits their dependencies before any result is reported. -/

open Lean Meta

/-- The logical axioms accepted by SQL certificates. User axioms and compiler-trust axioms
are excluded; {name}`propext`, {name}`Classical.choice` and {name}`Quot.sound` are permitted. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Lean's generated native-decision declaration prefix. A matching name component is
excluded from checked SQL evidence even when it appears through another declaration. -/
def nativeDecisionPrefix : String := "_native"

/-- Names that cannot justify a checked result: admitted proofs, native decision axioms and
declarations the caller excludes, such as the theorem currently being checked. -/
def forbiddenDependency (excluded : Array Name) (name : Name) : Bool :=
  excluded.contains name || name == ``sorryAx || name == ``Lean.ofReduceBool ||
    (name.toString.splitOn ".").any (·.startsWith nativeDecisionPrefix)

/-- Audit types and bodies transitively, including the types and values of used local
variables. The caller can exclude a theorem and local assumptions. User axioms are rejected;
only Lean's logical axioms are allowed. Kernel checking separately rejects unsafe declarations.
Use empty exclusions for an explicit witness outside automatic theorem checking.

Inside {name}`withAuditCache` with the same exclusions, a constant whose closure an earlier
audit of the operation accepted is not walked again. A successful audit records the constants
that it walked and that were in the environment when the operation started. -/
def auditDependencies (expressions : Array Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : MetaM Unit := do
  let cache := currentAuditCache (← getEnv) excluded
  let accepted ← match cache with
    | some cache => cache.accepted.get
    | none => pure {}
  let mut pending := expressions
  let mut seen : NameSet := {}
  let mut locals : FVarIdSet := {}
  while !pending.isEmpty do
    checkSystem "SQL certificate dependencies"
    let expression := pending.back!
    pending := pending.pop
    if expression.hasMVar then
      throwError "SQL certificate contains an unresolved metavariable"
    for name in expression.getUsedConstants do
      if forbiddenDependency excluded name then
        throwError "SQL certificate depends on excluded declaration {name}"
      if !seen.contains name && !accepted.contains name then
        seen := seen.insert name
        let info ← getConstInfo name
        if info.isAxiom && !allowedAxioms.contains name then
          throwError "SQL certificate depends on axiom {name}"
        pending := pending.push info.type
        if let some value := info.value? (allowOpaque := true) then
          pending := pending.push value
    for id in (Lean.collectFVars {} expression).fvarIds do
      if excludedLocals.contains id then
        throwError "SQL certificate depends on an excluded local assumption"
      if !locals.contains id then
        locals := locals.insert id
        let declaration ← id.getDecl
        pending := pending.push declaration.type
        if let some value := declaration.value? then
          pending := pending.push value
  if let some cache := cache then
    let started := cache.environment
    cache.accepted.modify fun accepted =>
      seen.foldl (fun accepted name => if started.contains name then accepted.insert name else accepted)
        accepted

/-- Check that the supplied expression proves exactly the supplied proposition in the
current local context, then audit all dependencies with {name}`auditDependencies`.
The kernel checks an application of {name}`id` at the expected proposition, so a searcher
cannot substitute a proof of another claim. No declaration is added to the environment.
Use this primitive to certify proofs from a custom candidate generator. -/
def certify (proposition proof : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : MetaM Expr := do
  let proposition ← instantiateMVars proposition
  let proof ← instantiateMVars proof
  unless ← isProp proposition do
    throwError "SQL certification expects a proposition"
  auditDependencies #[proposition, proof] excluded excludedLocals
  checkWithKernel (mkApp2 (mkConst ``id [Level.zero]) proposition proof)
  return proof

/-- Construct a decision proof and certify it in the kernel. A false proposition, missing
decision procedure or exhausted elaboration budget throws an exception; none is evidence
for the proposition. For example, this primitive can prove a concrete query observation. -/
def decideCertified (proposition : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : MetaM Expr := do
  let (reduced, decision) ← try
      pure (proposition, ← synthInstance (mkApp (mkConst ``Decidable) proposition))
    catch _ =>
      let reduced ← whnf proposition
      pure (reduced, ← synthInstance (mkApp (mkConst ``Decidable) reduced))
  let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  certify proposition (mkApp3 (mkConst ``of_decide_eq_true) reduced decision trueRefl) excluded excludedLocals

/-! Refute an equivalence claim by the runs that differ. The equivalence relations between programs
are equalities of profiles, whose first components are their actual observations. A false claim at a
concrete context can have actual runs that differ, and a decision procedure shows the difference. A claim
whose actual runs agree and whose branches differ is not refuted here. -/

/-- The equivalence relations between two programs at a context. Each compares profiles whose first components
observe the actual runs of the programs. The two programs are the second and third explicit arguments,
and the context is the last. -/
def programRelationNames : Array Name :=
  #[``Sql.EquivAt, ``Sql.ObservationEquivAt, ``Sql.View.EquivAt, ``Sql.View.ObservationEquivAt]

/-- A proof that two values differ. The proof decides the inequality when the type has a decision
procedure. Otherwise it finds a field of a structure that differs, in the kernel, and uses
{name}`congrArg` to lift the difference of the field. Fields without a decision procedure are skipped. The
fuel bounds the depth of nested structures. A pair of values that do not differ in any decidable
field throws, because it gives no refutation. -/
def refuteDifference (excluded : Array Name) (excludedLocals : Array FVarId) :
    Nat → Expr → Expr → MetaM Expr
  | 0, _, _ => throwError "the values do not differ in a decidable field within the nesting limit"
  | depth + 1, left, right => do
    let equality ← mkEq left right
    try return ← decideCertified (mkNot equality) excluded excludedLocals catch _ => pure ()
    let type ← whnf (← inferType left)
    let some structureName := type.getAppFn.constName?
      | throwError "the values have no decision procedure and are no structure"
    unless isStructure (← getEnv) structureName do
      throwError "the values have no decision procedure and are no structure"
    for field in getStructureFields (← getEnv) structureName do
      let attempted ← try
          let different ← refuteDifference excluded excludedLocals depth
            (← mkProjection left field) (← mkProjection right field)
          let projection ← withLocalDeclD `value type fun value => do
            mkLambdaFVars #[value] (← mkProjection value field)
          some <$> withLocalDeclD `same equality fun same => do
            mkLambdaFVars #[same] (mkApp different (← mkCongrArg projection same))
        catch _ => pure none
      if let some proof := attempted then return proof
    throwError "the values do not differ in a decidable field"

/-- The depth of nested structures that the comparison of actual runs follows: a run, its connection, the
state of the connection and its database. -/
def actualRunNesting : Nat := 6

/-- A proof of {lit}`False` from a proof of an equivalence claim, when the actual runs of the claim differ at
its concrete context. The difference is decided and certified in the kernel. The result is none when the
claim is no such relation. A relation whose actual runs agree, or that no decision procedure compares,
throws, because it gives no refutation. -/
def refuteByActualRun? (claimed : Expr) (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) :
    MetaM (Option Expr) := do
  let proposition ← instantiateMVars (← inferType claimed)
  unless programRelationNames.any proposition.getAppFn.isConstOf do return none
  let actual ← mkAppM ``observationProfile_actual #[claimed]
  let some (_, left, right) := (← inferType actual).eq?
    | throwError "Cannot compare actual observations for this SQL relation; supply an explicit proof"
  let different ← refuteDifference excluded excludedLocals actualRunNesting left right
  return some (mkApp different actual)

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
