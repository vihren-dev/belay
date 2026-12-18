import Belay.Sqlite.Check.Diagnostics
import Belay.Sqlite.Check.Example

set_option doc.verso true

/-! Native completed declaration information identifies the original closed statements.
Saved environments retain anonymous examples; proof-body local contexts are never imported. -/

namespace Belay.Sqlite.Check
open Lean Meta Elab Term

/-- A completed theorem statement and its original source context. The closed type includes
all section hypotheses that Lean retained, including those used only by the proof. -/
structure Statement where
  /-- The declaration being checked; its name is excluded from all certificates. -/
  name : Name
  /-- The original closed proposition, rather than the proof body or a local goal. -/
  proposition : Expr
  /-- The native saved environment/options for this declaration, including anonymous examples. -/
  context : ContextInfo
  /-- The declaration binder or anonymous statement range used for diagnostics. -/
  ref : Syntax

/-- Discovery data from native information nodes, before their completed types are selected. -/
private structure Discovery where
  /-- Every named binder or body declaration introduced in this command is excluded. -/
  names : Array Name := #[]
  /-- Binder source references identify named statements independently of proof syntax. -/
  references : Array (Name × Syntax) := #[]
  /-- Saved native body contexts supply names and environments, never proof evidence. -/
  bodies : Array (Name × ContextInfo × Syntax) := #[]

/-- Collect completed theorem types from native information trees. The traversal checks
cancellation at each information node. Mutual peers and generated body declarations join
the exclusion set. Other definitions are not checked. Anonymous examples are recognized by their native declaration binder at the {lit}`example` keyword
and a closed proposition type; they use their
saved environment even though Lean removes them from the ordinary command environment. -/
def statements (command : Syntax) (trees : PersistentArray InfoTree) :
    TermElabM (Array Statement × Array Name) := do
  let mut found : Discovery := {}
  for tree in trees do
    found ← tree.foldInfoM (init := found) fun context info found => do
      checkSystem "SQL statement discovery"
      let mut found := found
      if let .ofTermInfo termInfo := info then
        if termInfo.isBinder && termInfo.expr.isConst then
          let name := termInfo.expr.constName!
          found := { found with
            names := found.names.push name
            references := found.references.push (name, termInfo.stx) }
      if (Term.getBodyInfo? info).isSome then
        if let some name := context.parentDecl? then
          found := { found with
            names := found.names.push name
            bodies := found.bodies.push (name, context, info.stx) }
      return found
  let currentEnvironment ← getEnv
  let mut result : Array Statement := #[]
  for (name, context, body) in found.bodies do
    if result.any (·.name == name) then continue
    let environment := if context.env.contains name then context.env
      else context.cmdEnv?.getD currentEnvironment
    let some declaration := environment.find? name | continue
    let anonymous := command.find? fun node =>
      node.getKind == ``Parser.Command.example && node[0].getRange?.isSome &&
        found.references.any (fun entry => entry.1 == name &&
          entry.2.getRange? == node[0].getRange?)
    unless declaration matches .thmInfo _ do
      unless anonymous.isSome && (← withEnv environment <| isProp declaration.type) do continue
    let ref := (found.references.find? (·.1 == name)).map (·.2) |>.getD
      (Syntax.ofRange { start := command.getPos?.getD 0, stop := body.getPos?.getD 0 })
    result := result.push {
      name
      proposition := declaration.type
      context := { context with env := environment }
      ref }
  return (result, found.names)

end Belay.Sqlite.Check

/-! The explicit SQL checking command elaborates a proposition in its native local context
and delegates search, certification and replay to the shared checking operation. -/

namespace Belay.Sqlite
open Lean Elab Command Meta

/-- Check a proposition with kernel-certified proof search or a replayable counterexample.
For example, {lit}`#sql_check ∀ db : Database, Empty (sql "SELECT 1") db` reports false.
Optional {lit}`with (schema := database)`, repeated {lit}`(db := database)`,
{lit}`(env := environment)` and {lit}`(input name := value)` guide the same checker.
The inputs direct the search only and do not change the claim.
The {lit}`sql.checkBudget` and {lit}`sql.checkCandidates` options bound the search;
an unknown result proves nothing. The command adds no theorem.
A false answer is a warning, so the editor marks the refuted claim as a problem.
A proved or unknown answer is an information message. -/
syntax (name := sqlCheckCommand) "#sql_check " term
  (" with " sqlCheckInput+)? : command

/-- The note of an unknown answer to a claim that has a search schema from
{lit}`with (schema := shop)` and no {name}`Database.HasCatalog` premise. The input only tells the
search where to look, so the claim can be false on a database of another schema, and no proof of
it exists. Such an answer can hide a claim that is false as written (issue #375). The note tells
the user how to state the claim for the databases of the schema. Other answers get no note. -/
def schemaOnlyDirectsNote (proposition : Expr) (inputs : Array (TSyntax `sqlCheckInput))
    (outcome : Check.Outcome) : MetaM (Option MessageData) := do
  unless outcome.result matches .unknown do return none
  let schemas := inputs.filterMap fun input => match input with
    | `(sqlCheckInput| ($kind:ident := $value)) => if kind.getId == `schema then some value else none
    | _ => none
  let some schema := schemas[0]? | return none
  let premises ← try Check.domainSchemas proposition catch _ => pure #[]
  unless premises.isEmpty do return none
  return some m!"Note: (schema := {schema}) only directs the search. The claim is about all \
    databases, also those of other schemas. To make the claim about the databases of {schema} only, \
    write `on {schema}` after `preserves` or `succeeds`, or add the premise (·.HasCatalog {schema})."

/-- Elaborate the original proposition in the command's local context and display only the
shared checker's result, with the note of {name}`schemaOnlyDirectsNote` when it applies. A refuted
claim is logged as a warning, and a proved or unknown claim as an information message. The
warning does not stop elaboration, so a file can keep a false claim on purpose; only a build with
{lit}`lake build --wfail` fails on it. Normal Lean cancellation remains attached to this command. -/
@[command_elab sqlCheckCommand]
def elabSqlCheckCommand : CommandElab := fun stx => do
  let `(command| #sql_check $proposition $[with $inputs:sqlCheckInput*]?) := stx
    | throwUnsupportedSyntax
  let (message, severity) ← runTermElabM fun _ => Term.withoutErrToSorry do
    let proposition ← Term.elabTerm proposition (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let proposition ← instantiateMVars proposition
    let inputs := inputs.getD #[]
    let outcome ← Check.configuredCheck proposition inputs
    let message ← Check.describe outcome
    let message := match ← schemaOnlyDirectsNote proposition inputs outcome with
      | some note => message ++ m!"\n{note}"
      | none => message
    let severity : MessageSeverity := match outcome.result with
      | .refuted .. => .warning
      | .proved .. | .unknown => .information
    return (message, severity)
  logAt stx message severity

end Belay.Sqlite

/-! Native command linters check completed SQL statements without replacing declaration
elaboration. Search uses the native cancellation token and no proof-body local assumptions. -/

/-- Check SQL theorem statements automatically. Set false to keep only explicit commands
and tactics. Resource exhaustion remains unknown and never alleges a false statement. -/
register_option sql.check : Bool := {
  defValue := true
  descr := "automatically check SQL theorem statements with the configured finite budget" }

namespace Belay.Sqlite.Check
open Lean Meta Elab Term Command

/-- A checked result and independently checked text to append after the original command. -/
private structure AutomaticResult where
  /-- Only the shared operation supplies truth results and validated SQL replay. -/
  outcome : Outcome
  /-- Independently parsed, elaborated and certified example text. -/
  exampleText : String

/-- Check one original closed statement in its saved environment, retaining the native
cancellation token and the remaining command budget. -/
private def checkStatement (statement : Statement) (excluded : Array Name) :
    TermElabM (Option AutomaticResult) :=
  withEnv statement.context.env <| withOptions (fun _ =>
    maxRecDepth.set statement.context.options (sql.checkRecursionLimit.get statement.context.options)) do
    let options ← getOptions
    if !sql.check.get options || sql.checkRecursionLimit.get options == 0 then return none
    attempt do
      unless (← sqlMention? statement.proposition) == some true do
        throwError "the statement has no available SQL check"
      let remaining := (← getRemainingHeartbeats) / 1000
      let outcome ← check statement.proposition remaining (configuredSamples options)
        (sql.checkShrinkAttempts.get options) (excluded := excluded)
        (recursionLimit := sql.checkRecursionLimit.get options)
      let exampleText ← checkedExample statement.proposition outcome excluded
      return { outcome, exampleText }

/-- Emit only checked results, using a zero-width native suggestion after the command.
The original false statement keeps its error until edited; the added example is independent.
An unknown result has no certificate, so it reports nothing. -/
private def reportStatement (command : Syntax) (statement : Statement)
    (result : AutomaticResult) : TermElabM Unit :=
  withEnv statement.context.env do
    let title ← match result.outcome.result with
      | .refuted .. =>
        logErrorAt statement.ref (← describe result.outcome)
        pure "Add as a regression example"
      | .proved .. => pure "Add checked proof example"
      | .unknown => return
    let position := command.getTailPos?.getD 0
    Meta.Tactic.TryThis.addSuggestion statement.ref
      { suggestion := result.exampleText, toCodeActionTitle? := some (fun _ => title) }
      (origSpan? := some (Syntax.ofRange { start := position, stop := position }))
      (header := title ++ ":")

/-- Recover native command-local options before selecting the shared work budget. Lean's
{lit}`set_option … in` wrapper has restored the outer scope when completed linters run. -/
private partial def commandOptions (command : Syntax) : TermElabM Options := do
  checkSystem "SQL command options"
  if command.isOfKind ``Parser.Command.in then
    let options ← if command[0].isOfKind ``Parser.Command.set_option then
        Prod.fst <$> Elab.elabSetOption command[0][1] command[0][3]
      else getOptions
    withOptions (fun _ => options) <| commandOptions command[2]
  else getOptions

/-- Register with Lean's native completed-command linter pipeline. Ordinary declaration
elaboration, including native asynchronous and mutual proofs, retains its existing handler.
Discovery, all statements in a command and native suggestions share one configured budget. -/
private def automaticLinter : Command.Linter where
  name := `Belay.Sqlite.Check.automaticLinter
  run := fun command => do
    let trees := (← getInfoState).trees
    liftTermElabM do
      let some options ← attempt (commandOptions command) | return
      unless sql.check.get options do return
      if sql.checkRecursionLimit.get options == 0 then return
      let emitted ← withOptions (fun _ => maxRecDepth.set options (sql.checkRecursionLimit.get options)) <|
        withinBudget (sql.checkBudget.get options) do
          let (statements, excluded) ← statements command trees
          for statement in statements do
            let result ← checkStatement statement excluded
            if let some result := result then reportStatement command statement result
          let state ← getThe Core.State
          return (state.messages, state.infoState)
      -- The common speculative boundary discards diagnostics. Publish the fully prepared
      -- native messages/actions only after its final resource check succeeds.
      if let some (messages, infoState) := emitted then
        modifyThe Core.State fun state => { state with messages, infoState }

initialize Command.addLinter automaticLinter

end Belay.Sqlite.Check
