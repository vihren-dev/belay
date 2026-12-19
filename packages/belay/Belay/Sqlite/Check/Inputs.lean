import Belay.Sqlite.Check.Operation

set_option doc.verso true

/-! Shared input spelling keeps explicit witness selection independent of searched checking.
The two-word form distinguishes a quantified input named env from the execution environment. -/

namespace Belay.Sqlite.Check
open Lean

/-- One explicit search input. A schema guides generation; repeated databases give an ordered
candidate sequence. Named inputs match quantified binders, including binders named env or schema. -/
declare_syntax_cat sqlCheckInput
syntax "(" ident ":=" term ")" : sqlCheckInput
syntax "(" ident ident ":=" term ")" : sqlCheckInput

end Belay.Sqlite.Check

/-! Explicit commands, searched tactics and automatic checks share these finite controls. Heartbeats bound
elaborator and kernel work, and the time limit bounds compiled work. The programmatic checker accepts
custom policies directly. -/

/-- A finite Lean heartbeat budget for SQL checks; zero returns unknown without searching.
Automatic checking shares it across discovery, all declarations in one command and the
suggested examples. The default permits small independently rechecked SQL refutations. -/
register_option sql.checkBudget : Nat := {
  defValue := 100000
  descr := "SQL checking budget in Lean heartbeat units (zero disables checking)" }

/-- Reduction depth for a SQL check; zero disables it. The caller's depth is restored. -/
register_option sql.checkRecursionLimit : Nat := {
  defValue := Belay.Sqlite.Check.defaultRecursionLimit
  descr := "finite reduction depth for SQL checking" }

/-- Seed for the shared Plausible proposals; leave zero for reproducible defaults. -/
register_option sql.checkSeed : Nat := {
  defValue := 0
  descr := "seed for SQL counterexample sampling" }

/-- Size parameter for the shared sampler; row and candidate bounds still apply. -/
register_option sql.checkSize : Nat := {
  defValue := 2
  descr := "size parameter for SQL counterexample sampling" }

/-- Maximum rows in each sampled table; explicit witnesses retain their own rows. -/
register_option sql.checkMaxRows : Nat := {
  defValue := 2
  descr := "maximum generated rows per SQL table" }

/-- Seeded proposals after the small table contents. -/
register_option sql.checkRandomSamples : Nat := {
  defValue := 4
  descr := "random SQL database proposals per parameter value" }

/-- Maximum candidates, including supplied witnesses and screened candidates; zero skips all candidates. -/
register_option sql.checkCandidates : Nat := {
  defValue := 10000
  descr := "maximum SQL counterexample candidates" }

/-- Time limit of the compiled work of one SQL check (screen, candidates, data), in milliseconds. -/
register_option sql.checkTimeLimit : Nat := {
  defValue := Belay.Sqlite.Check.defaultTimeLimit
  descr := "time limit in milliseconds of the compiled work of one SQL check" }

/-- Maximum shrink attempts after a checked witness; zero retains that witness directly. -/
register_option sql.checkShrinkAttempts : Nat := {
  defValue := 16
  descr := "maximum SQL counterexample shrink steps; the checker certifies only the smallest result" }

namespace Belay.Sqlite.Check
open Lean

/-- Read the shared sampling controls. Explicit terms can then extend this configuration;
programmatic callers can instead construct {name}`SampleConfig` themselves. -/
def configuredSamples (options : Options) : SampleConfig := {
  seed := sql.checkSeed.get options
  size := sql.checkSize.get options
  maxRows := sql.checkMaxRows.get options
  randomSamples := sql.checkRandomSamples.get options
  candidates := sql.checkCandidates.get options
  timeLimit := sql.checkTimeLimit.get options }

/-! Supplied search inputs are ordinary Lean terms. They become proposals for the existing
checker, which still certifies the original proposition and validates each replay. -/

open Lean Meta Elab Term

/-- Elaborate a supplied term at its source location without error-to-sorry recovery. -/
private def inputTerm (stx : Syntax) (expected : Option Expr := none) : TermElabM Expr :=
  withRef stx <| withoutErrToSorry do
    let value ← elabTerm stx expected
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value

/-- Add typed explicit inputs to the configured sampler. Every supplied database uses the
same final environment and named inputs, independently of input order. Without
{lit}`(schema := database)`, the first supplied database is also the search schema: the
generated candidates have its catalog and variants of its rows. -/
def elaborateInputs (inputs : Array (TSyntax `sqlCheckInput)) : TermElabM SampleConfig := do
  let mut samples := configuredSamples (← getOptions)
  let mut databases := #[]
  let mut environmentSeen := false
  for entry in inputs do
    match entry with
    | `(sqlCheckInput| ($kind:ident := $value)) =>
      if kind.getId == `schema then
        if samples.schema.isSome then throwErrorAt entry "supply only one SQL search schema"
        samples := { samples with schema := some (← inputTerm value (some (mkConst ``Database))) }
      else if kind.getId == `db then
        databases := databases.push (← inputTerm value (some (mkConst ``Database)))
      else if kind.getId == `env then
        if environmentSeen then throwErrorAt entry "supply only one SQL search environment"
        environmentSeen := true
        samples := { samples with environment := ← inputTerm value (some (mkConst ``Env)) }
      else throwErrorAt kind "expected schema, db or env; use (input name := value) for a quantified input"
    | `(sqlCheckInput| ($kind:ident $name:ident := $value)) =>
      unless kind.getId == `input do throwErrorAt kind "expected (input name := value)"
      if samples.named.any (fun entry => entry.1 == name.getId) then
        throwErrorAt name "supply only one value for this quantified input"
      samples := { samples with named := samples.named.push (name.getId, ← inputTerm value) }
    | _ => throwUnsupportedSyntax
  return { samples with schema := samples.schema.or databases[0]?, witnesses := databases.map fun database =>
    { database, environment := samples.environment, named := samples.named } }

/-- Run the common checker with frontend options and optional supplied terms. Input elaboration
and checking share one heartbeat budget. When the check uses the whole budget, its unknown result keeps
its reason. Type errors retain their input locations; exhaustion
is unknown and cancellation propagates. A displayed proof script is printed, parsed and
checked again against the original proposition inside that budget. Exclusions apply to both
the returned certificate and the printed script. Custom generators can use {name}`check` and
{name}`SampleConfig.witnesses` directly, without a notation-specific interface. -/
def configuredCheck (proposition : Expr) (inputs : Array (TSyntax `sqlCheckInput) := #[])
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) :
    TermElabM Outcome := do
  let options ← getOptions
  let recursionLimit := sql.checkRecursionLimit.get options
  if recursionLimit == 0 then return {}
  -- The end of the budget aborts the command after the check; this keeps the reason of its unknown result.
  let unknown ← IO.mkRef ({} : Outcome)
  let result ← withOptions (maxRecDepth.set · recursionLimit) <|
    withinBudget (sql.checkBudget.get options) do
      let samples ← elaborateInputs inputs
      let outcome ← check proposition (← remainingUnits) samples (sql.checkShrinkAttempts.get options)
        (excluded := excluded) (excludedLocals := excludedLocals)
        (recursionLimit := recursionLimit)
      if outcome.result matches .unknown then unknown.set outcome
      match outcome.result with
      | .proved proof =>
        let printed ← attempt do
          let printable := printableScript proof.tactic
          let text ← PrettyPrinter.ppTactic ⟨printable⟩
          let .ok tactic := Parser.runParserCategory (← getEnv) `tactic text.pretty
            | throwError "SQL proof script could not be printed as Lean syntax"
          proveWith proposition tactic excluded excludedLocals
        return printed.map (fun proof => { outcome with result := .proved proof }) |>.getD {}
      | .refuted .. | .unknown => return outcome
  return result.getD (← unknown.get)

end Belay.Sqlite.Check
