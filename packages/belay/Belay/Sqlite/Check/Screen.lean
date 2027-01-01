import Belay.Sqlite.Check.Certificates
import Belay.Sqlite.Check.Shrink

set_option doc.verso true

/-! Compiled work of a SQL check. The checker computes candidates, screens and data with the
compiled code of their definitions, which is fast and counts no heartbeats. The kernel still
decides every result. This module bounds compiled work by a time limit for the whole check, and
refuses to compile terms that reach code whose implementation is not its definition. -/

namespace Belay.Sqlite.Check

open Lean Meta Elab Term

/-- The time limit of the compiled work of one checking operation. Only the time that the
operation waits for compiled work counts; the elaborator and the kernel count heartbeats
instead. -/
structure CompiledLimit where
  /-- The milliseconds of waiting for compiled work that the operation has left. It is a
  reference, so that the time stays spent when a failed attempt restores the elaboration state. -/
  remaining : IO.Ref Nat
  /-- Whether compiled work of the operation reached the limit. It is a reference for the same
  reason. -/
  expired : IO.Ref Bool
  /-- Why the search of the operation ended without a result, when a limit or a missing screen
  explains it. It is a reference for the same reason. -/
  reason : IO.Ref (Option String)

instance : Nonempty CompiledLimit :=
  ⟨{ remaining := Classical.ofNonempty, expired := Classical.ofNonempty, reason := Classical.ofNonempty }⟩

/-- The time limit of the current checking operation, when there is one. The state is local to
the environment branch, as the record of the certificate audit is. -/
initialize compiledLimitExtension : EnvExtension (Option CompiledLimit) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Run an operation that may wait for compiled work for the given number of milliseconds in
total, and restore the previous limit afterwards. Use it around one checking operation. -/
def withCompiledLimit [Monad m] [MonadEnv m] [MonadLiftT BaseIO m] [MonadFinally m]
    (milliseconds : Nat) (action : m α) : m α := do
  let previous := compiledLimitExtension.getState (← getEnv)
  let expired ← (IO.mkRef false : BaseIO (IO.Ref Bool))
  let reason ← (IO.mkRef none : BaseIO (IO.Ref (Option String)))
  let remaining ← (IO.mkRef milliseconds : BaseIO (IO.Ref Nat))
  modifyEnv (compiledLimitExtension.setState · (some { remaining, expired, reason }))
  try action
  finally modifyEnv (compiledLimitExtension.setState · previous)

/-- Whether the compiled work of the current operation reached its time limit. False outside a
checking operation. -/
def compiledLimitExpired : CoreM Bool := do
  match compiledLimitExtension.getState (← getEnv) with
  | some limit => limit.expired.get
  | none => return false

/-- The milliseconds of waiting for compiled work that the current operation has left. None
outside a checking operation. -/
def compiledTimeLeft : CoreM (Option Nat) := do
  match compiledLimitExtension.getState (← getEnv) with
  | some limit => some <$> limit.remaining.get
  | none => return none

/-- The text of an unknown result that the time limit stopped. -/
def timeLimitReason : String :=
  "the search reached its time limit; increase sql.checkTimeLimit to search longer"

/-- Record why the search of the current operation ends without a result. The first reason
stays. Outside a checking operation it does nothing. -/
def recordReason (text : String) : CoreM Unit := do
  if let some limit := compiledLimitExtension.getState (← getEnv) then
    limit.reason.modify (·.or (some text))

/-- The recorded reason of the current operation ({name}`recordReason`), if any. -/
def recordedReason : CoreM (Option String) := do
  match compiledLimitExtension.getState (← getEnv) with
  | some limit => limit.reason.get
  | none => return none

/-- Wait for compiled work in a dedicated task. The wait checks cancellation. Its time counts
against the time limit of the operation ({name}`withCompiledLimit`); when the time that is left
runs out, the wait records the limit and throws.
Compiled code cannot be stopped, so an abandoned task runs to the end of its computation; its
result is not used. Outside a checking operation there is no time limit. -/
def awaitCompiled (work : Unit → α) : CoreM α := do
  let limit := compiledLimitExtension.getState (← getEnv)
  if let some limit := limit then
    if ← limit.expired.get then throwError timeLimitReason
  let start ← IO.monoMsNow
  let deadline ← match limit with
    | some limit => pure (some (start + (← limit.remaining.get)))
    | none => pure none
  let task := Task.spawn (prio := .dedicated) work
  repeat
    if ← IO.hasFinished task then
      if let some limit := limit then
        let waited := (← IO.monoMsNow) - start
        limit.remaining.modify (· - waited)
      return task.get
    Core.checkInterrupted
    if let (some limit, some deadline) := (limit, deadline) then
      if (← IO.monoMsNow) ≥ deadline then
        limit.remaining.set 0
        limit.expired.set true
        limit.reason.modify (·.or (some timeLimitReason))
        throwError timeLimitReason
    IO.sleep 1
  return task.get

/-- The roots of the modules whose compiled code the checker runs without looking into it: Lean's
own modules and the modules of this repository's packages. The domain owns the generated
constructor indices of SQLite syntax, even though their names start with {lit}`Belay`. -/
def trustedModuleRoots : Array Name := #[`Init, `Std, `Lean, `Belay, `BelaySqliteDomain]

/-- Why compiled code of the constant can differ from its definition: an {lit}`implemented_by` or
{lit}`extern` implementation, an {lit}`unsafe` constant, or an opaque constant, which is how Lean
keeps a {lit}`partial` definition. None for other constants. -/
def compiledDifference? (environment : Environment) (name : Name) : Option String := do
  let info ← environment.find? name
  if (Compiler.getImplementedBy? environment name).isSome then some "has an implemented_by implementation"
  else if isExtern environment name then some "has an extern implementation"
  else if info.isUnsafe then some "is unsafe"
  else if info matches .opaqueInfo _ then some "is opaque or partial"
  else none

/-- Check that compiled code of the term computes what its definitions say: no constant that the
term reaches, outside the modules of {name}`trustedModuleRoots`, has a compiled implementation
that can differ from its definition ({name}`compiledDifference?`). The walk follows the values of
definitions outside those modules. It throws with the first such constant. -/
def checkCompiledClosure (expression : Expr) : MetaM Unit := do
  let environment ← getEnv
  let trusted (name : Name) : Bool :=
    match environment.getModuleIdxFor? name with
    | some index => trustedModuleRoots.contains (environment.header.moduleNames[index.toNat]!).getRoot
    | none => false
  let mut pending := expression.getUsedConstants
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    checkSystem "SQL compiled closure"
    let name := pending.back!
    pending := pending.pop
    if seen.contains name || trusted name then continue
    seen := seen.insert name
    if let some reason := compiledDifference? environment name then
      throwError "SQL checking does not run compiled code of {.ofConstName name}, which {reason}"
    -- Compiled code erases proofs, so the walk follows definitions and not theorems.
    if let some (.defnInfo definition) := environment.find? name then
      pending := pending ++ definition.value.getUsedConstants

/-- Compile a closed term of the given type. Only {lit}`compiledValue` and the screen use it. -/
private unsafe def compileUnsafe (α : Type) [Nonempty α] (type expression : Expr) : TermElabM α :=
  evalExpr α type expression

/-- Compile a closed term of the given type with Lean's compiler ({name}`Lean.Meta.evalExpr`). -/
@[implemented_by compileUnsafe]
opaque compileTerm (α : Type) [Nonempty α] (type expression : Expr) : TermElabM α

/-- Compile a closed term after its closure check ({name}`checkCompiledClosure`), and compute its
value in a dedicated task ({name}`awaitCompiled`). The result is untrusted until the caller checks
it against the term in the kernel. -/
def compiledValue (α : Type) [Nonempty α] (type expression : Expr) : TermElabM α := do
  checkCompiledClosure expression
  let unit := Lean.mkConst ``Unit
  let thunk ← compileTerm (Unit → α) (← mkArrow unit type) (.lam `unit unit expression .default)
  awaitCompiled thunk

/-! The compiled screen of a claim. The search runs it on many candidate databases and certifies
only the candidates that it accepts. The screen only proposes: certification in the kernel
decides each result, so a wrong screen can waste time or miss a counterexample, and cannot give
a wrong result. -/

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
are not compiled ({name}`SufficientTest.check`). For equivalence, a differing sample
proposes a counterexample only if one side certifies a single execution.
All other comparisons are undecided. The fuel bounds the binders. -/
def screenBody (choose : Name → Expr → MetaM Expr) : Nat → Expr → MetaM Expr
  | 0, _ => throwError "the claim has more binders than the screen follows"
  | fuel + 1, proposition => do
    if !proposition.isForall then
      try return ← outcomeTerm proposition catch _ => pure ()
      if programRelationNames.any proposition.getAppFn.isConstOf then
        return ← withLocalDeclD `claimed proposition fun claimed => do
          let comparison ← sampleComparison claimed
          let type ← inferType comparison
          let some (_, unique, _) := type.bindingDomain!.eq?
            | throwError "expected a Boolean singleton test"
          let some (_, left, right) := type.bindingBody!.eq?
            | throwError "the actual runs of this relation cannot be compared"
          if left.containsFVar claimed.fvarId! || right.containsFVar claimed.fvarId! then
            throwError "the actual runs of this relation cannot be compared"
          let differ ← differenceTerm actualRunNesting left right
          mkAppM ``cond #[mkApp2 (mkConst ``Bool.and) unique differ,
            mkConst ``TestOutcome.fails, mkConst ``TestOutcome.undecided]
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
