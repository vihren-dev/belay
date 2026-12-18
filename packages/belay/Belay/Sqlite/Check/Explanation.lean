import Belay.Sqlite.Claims.ApplicationLaws
import Belay.Sqlite.Claims.Assertions
import Lean.Elab.Command

set_option doc.verso true

/-! The plain-word explanation of the two simulation claims, for the {lit}`#explain` command (ADR 0017,
S8). The text reads the head and the arguments of the elaborated claim, so it states the admitted
contexts, the migration domain, the context relation and the call conditions of the claim that the
user wrote, and it tells the full-state claim from the scoped claim. It gives no semantics of its own. -/

namespace Belay.Sqlite

open Lean

/-- Whether a predicate is the function that is true at every context, which is the admitted predicate
of a claim without a guard. -/
def admitsEveryContext (predicate : Expr) : Bool :=
  match predicate.consumeMData with
  | .lam _ _ body _ => body.consumeMData.isConstOf ``True
  | _ => false

/-- Explain a full-state or a scoped simulation claim after elaboration. The text states the admitted
contexts, the migration domain, the observation scope, the context relation and the call conditions.
It returns none for any other proposition. The two claims differ in what they compare: the full-state
claim compares complete final contexts, and the scoped claim compares results, outputs and the
relation only. -/
def applicationExplanation (claim : Expr) : Option MessageData :=
  let arguments := claim.getAppArgs
  let isScoped := claim.getAppFn.constName? == some ``ScopedClaim
  let admitted := arguments[if isScoped then arguments.size - 3 else arguments.size - 2]?
  let domain := match admitted with
    | some predicate => if admitsEveryContext predicate then
        m!"Admitted contexts: every execution context, so the claim covers any clock, counters, settings and statement index at which the migration succeeds."
      else m!"Admitted contexts: the contexts that satisfy {predicate}. A guard is read by Holds.inContext at the real context, with its clock, counters and settings. A context that fails it adds no obligation."
    | none => m!""
  let shared := m!"Migration domain: the claim applies at an admitted context only when the migration succeeds at that original context, on its actual run and on every permitted raw or concrete branch. Where it fails, the instance is vacuous. The quiet view hides only the successful outputs of the migration; errors, stops and returned values remain. The statement index counts every migration step."
  match claim.getAppFn.constName? with
  | some ``Simulation => some
    m!"Full-state simulation claim.\n{domain}\n{shared}\nCall conditions, for every call name and argument: the old call followed by the migration commutes with the migration followed by the partner call. Both orders return the call's result, and compare the projected outputs of the actual run and of every branch and the complete final connection, clock and raw next-statement index exactly, including counters and transaction snapshots. The old call also keeps the domain: every branch that returns a value ends at an admitted context where the migration succeeds.\nConsequence: it lifts to every application over the calls (Simulation.commutes_application), also when later calls depend on earlier results. It fails for a call when the migration changes a part of the context that the call moves differently, for example a trigger that raises the change counter."
  | some ``ScopedClaim => some
    m!"Scoped simulation claim.\n{domain}\n{shared}\nContext relation: {arguments[arguments.size - 2]?.getD (mkConst ``True)}. The relation is the only place where the two sides may differ.\nEntry condition: every returning branch of the migration, from an admitted context where it succeeds, reaches a context that the relation relates to the original context.\nCall conditions, for every call name and argument and every pair of related contexts: the old call and its partner give equal results and equal outputs on the actual run, every branch of one has a matching branch of the other in both directions, and the final contexts are related again. Each side runs from its own clock, statement index and connection.\nConsequence: it lifts to every application over the calls (ScopedSimulation.application and ScopedClaim.application). It never claims that the final contexts are equal: counters, indexes and other parts that the relation ignores can differ. A call that reads such a part fails the call condition."
  | _ => none

open Lean

/-- Explain the four fresh migration-pattern primitives after elaboration. The
message states their segments, quantifiers, original-context success domain,
vacuity and observation scope. Other propositions return none; callers must report
that unsupported claim instead of guessing its meaning. -/
def migrationExplanation (claim : Expr) : Option MessageData := do
  let weak ← match claim.getAppFn.constName?, claim.getAppArgs.toList with
    | some ``Migration.QueryPreserves, [_, _, _, _, _]
    | some ``Migration.QueryTranslates, [_, _, _, _, _, _, _] => some true
    | some ``Migration.Commutes, [_, _, _, _, _]
    | some ``Migration.CommutesAs, [_, _, _, _, _, _] => some false
    | _, _ => none
  let domain := m!"For every valid bundled database admitted by the claim's predicate, and every complete fresh environment, compare only when the migration succeeds at that original context on its actual run and every permitted raw or concrete branch. Earlier trace success is not an added premise. If the migration fails there, that instance is vacuous; prove migration success separately. A where SQL guard uses Holds: every permitted query result must contain a row without error. It uses the database's default Script.outputOn observation, not the comparison environment."
  let segments := if weak then
    m!"Compare the original read-only query with the replacement read-only query after the migration."
    else m!"Compare application followed by the migration with the migration followed by replacement. Both orders return the application's value. A migration failure after the moved application remains observable and cannot remove the original context from the domain."
  let observations := if weak then
    m!"Compare returned values and projected output traces, including actual-run agreement and all permitted branch observations. Final connection state, clock and next index are omitted. This weak comparison does not justify an arbitrary later continuation."
    else m!"Compare returned values and projected output traces, including actual-run agreement and all permitted branch observations. Compare the complete final connection, clock and raw next-statement index exactly, including counters and transaction snapshots."
  return m!"{domain}\n{segments}\nHide only successful outputs from the identified migration segment. Retain errors, unmodeled stops and partial traces; projection never changes execution or the returned value.\n{observations}"

/-!
Plain-word explanations of fresh-run claims, ordinary Std.Do triples and success claims for the
{lit}`#explain` command. An explanation reads the head of the elaborated claim and the constants
of its postcondition, so it states the entry, the captured start, the error policy and the query
observation without a new semantics. It explains an ordinary triple only for the {lit}`Sql`
monad, because only there the contexts and branches are those of the SQL execution model.
-/

/-- The postcondition constructors that state the total error policy. The explanation names a
policy only when the postcondition itself is an application of one of them. -/
def totalPolicyNames : List Name := [``andOk, ``andOkWith]

/-- The postcondition constructors that state the conditional error policy. The explanation names
a policy only when the postcondition itself is an application of one of them. -/
def conditionalPolicyNames : List Name := [``ifOk, ``ifOkWith]

/-- The constants of the default query assertions, which observe a database as {lit}`Holds`
does. The explanation lists the assertion when any of them occurs in the claim, in any position,
also under a negation: the observation context does not depend on the position. -/
def defaultObservationNames : List Name := [``Holds, ``holds, ``Holds.reached]

/-- The constants of the real-context query assertions. The explanation lists the assertion
when any of them occurs in the claim, in any position. -/
def contextObservationNames : List Name := [``holdsInContext, ``Holds.inContext]

/-- The error policy that a postcondition states. A postcondition that is an application of
{name}`andOk`, {name}`andOkWith`, {name}`ifOk` or {name}`ifOkWith` has that policy. Any other
postcondition, including a missing one, has no policy of its own: the text says so, and does not
guess from the constants inside it. For an ordinary triple the trace can hold outputs from
before the program, which the text states. -/
def policyExplanation (post : Option Expr) (ordinary : Bool) : MessageData :=
  let head := post.bind fun expression => expression.consumeMData.getAppFn.constName?
  let prefixText := fun (effect : String) => if ordinary then
    m!" An output that is not OK before the program, in the trace of the starting context, {effect}." else m!""
  match head with
  | some name =>
    if totalPolicyNames.contains name then
      m!"Error policy andOk: the whole trace must have no modeled SQL error, and the final property must hold.{prefixText "makes the claim false"}"
    else if conditionalPolicyNames.contains name then
      m!"Error policy ifOk: the final property is required only when the whole trace has no modeled SQL error. A modeled error removes the obligation. An unmodeled stop in the run of the program is never excused.{prefixText "removes the obligation"}"
    else
      m!"Error policy: not stated by ifOk or andOk. The postcondition determines how a modeled SQL error affects the claim. Every branch must still stay modeled."
  | none =>
    m!"Error policy: not stated by ifOk or andOk. The postcondition determines how a modeled SQL error affects the claim. Every branch must still stay modeled."

/-- The query observations that a claim mentions, found from the constants it uses
({name}`defaultObservationNames`, {name}`contextObservationNames`). The default assertions read
the database of a context as {name}`Holds` reads a database. The in-context assertion reads the
real context. A claim with neither mentions no query assertion. -/
def observationExplanation (claim : Expr) : MessageData :=
  let names := claim.getUsedConstants
  let uses := fun (candidates : List Name) => candidates.any names.contains
  let defaultText : List MessageData := if uses defaultObservationNames then
    [m!"Default query assertions (Holds, holds) read the database with the default observation: no clock, unknown counters, foreign keys off and no open transaction. Every permitted result must have a row. An empty, failed or unmodeled query does not hold. They assert nothing about the actual clock, counters or settings."] else []
  let contextText : List MessageData := if uses contextObservationNames then
    [m!"holdsInContext reads the actual clock at the next statement index and the actual counters, settings and open transaction of the context where it is evaluated. It runs no program step."] else []
  match defaultText ++ contextText with
  | [] => m!"The claim states no query assertion."
  | texts => MessageData.joinSep texts "\n"

/-- Whether the arguments of a Std.Do triple are those of a {name}`Sql` program with the
standard execution transformer {name}`sqlWPMonad`: the monad is {name}`Sql`, and the weakest
precondition instance is the projection {lit}`WPMonad.toWP` applied to the constant
{name}`sqlWPMonad` itself. Only then the contexts and branches of the explanation are those of the
SQL execution model. A triple over another monad, a copy of the instance or an instance that
merely mentions it is not explained. -/
def standardTransformer (arguments : Array Expr) : Bool :=
  arguments[0]?.bind (·.constName?) == some ``Sql &&
    match arguments[2]? with
    | some weakest =>
      let weakest := weakest.consumeMData
      weakest.getAppFn.constName? == some ``Std.Do.WPMonad.toWP &&
        (weakest.getAppArgs.back?.bind fun last => last.consumeMData.constName?) == some ``sqlWPMonad
    | none => false

/-- Explain a fresh-run claim, an ordinary Std.Do triple about a {name}`Sql` program or a success
claim after elaboration. The message states the entry assumptions, the scope of the captured
start, the error policy and the observation context. It returns none for any other proposition,
including a triple about another monad or with another transformer, so the caller reports it as unsupported instead of
inventing a meaning. -/
def freshExplanation (claim : Expr) : Option MessageData :=
  let branches := m!"Every permitted branch must return a value and stay modeled: the actual output and, for a oneOf output, each concrete choice of its rows."
  let arguments := claim.getAppArgs
  match claim.getAppFn.constName? with
  | some ``FreshTriple => some
    m!"Fresh-run claim. It covers every valid bundled database that satisfies the precondition and every complete environment (a clock and all three counters known). Each run starts at statement index 0 with an empty trace, on the idle connection that is built from that database and the environment's counters, with foreign keys off. The initial database is captured once and stays fixed for the whole claim, also after a bind. A database that fails the precondition adds no obligation.\n{branches} The postcondition holds at the final context of each branch.\n{policyExplanation none false}\n{observationExplanation claim}"
  | some ``FreshEnsures => some
    m!"Fresh-run claim. It covers every valid bundled database that satisfies the precondition and every complete environment (a clock and all three counters known). Each run starts at statement index 0 with an empty trace, on the idle connection that is built from that database and the environment's counters, with foreign keys off. The initial database is captured once and stays fixed for the whole claim, also after a bind. A database that fails the precondition adds no obligation.\n{branches} The postcondition holds at the final context of each branch.\n{policyExplanation arguments.back? false}\n{observationExplanation claim}"
  | some ``Std.Do.Triple =>
    if standardTransformer arguments then some
      m!"Ordinary triple. It covers every execution context that satisfies the precondition, whatever its clock, next statement index, counters, settings, open transaction and earlier trace. It is not a fresh-run claim: a precondition such as holds does not fix the starting context.\n{branches} The postcondition holds at the final context of each branch.\n{policyExplanation arguments.back? true}\n{observationExplanation claim}"
    else none
  | some ``Succeeds => some
    m!"Success claim. It covers every valid bundled database that satisfies the predicate and every complete environment. At index 0 with an empty trace, the program must run without a modeled SQL error and without an unmodeled stop on the actual output and, for a oneOf output, on each concrete choice of its rows. It equals the fresh-run claim with andOk ⌜True⌝. A database that fails the predicate adds no obligation.\n{observationExplanation claim}"
  | _ => none

/-- Explain a migration pattern, a simulation claim of a pairing, or a fresh-run, ordinary-triple or
success claim. -/
def claimExplanation (claim : Expr) : Option MessageData :=
  migrationExplanation claim <|> applicationExplanation claim <|> freshExplanation claim

open Lean Elab Command Term

/-- Explain an elaborated migration preservation, translation or commutation
proposition, a fresh-run claim, an ordinary Std.Do triple or a success claim. For
example, {lit}`#explain M preserves Q where G` describes the original migration-success
domain and the default SQL guard, and {lit}`#explain P ensures andOk ⌜True⌝ where G`
describes the fresh entry and the error policy. It proves no claim. -/
syntax (name := explainMigration) "#explain " term : command

/-- Elaborate a proposition before explaining its supported primitive head
({name}`claimExplanation`). This checks query admission and guard types. Unsupported
propositions receive a source diagnostic rather than an explanation that assigns them
invented semantics. -/
@[command_elab explainMigration]
def elabExplainMigration : CommandElab := fun command => do
  match command with
  | `(#explain $claim) => withRef claim do
    liftTermElabM <| withoutErrToSorry do
      let expression ← elabTermEnsuringType claim (some (mkSort Level.zero))
      synthesizeSyntheticMVarsNoPostponing
      let expression ← instantiateMVars expression
      match claimExplanation expression with
      | some explanation =>
        let written := claim.raw.reprint.getD "<generated migration claim>"
        logInfo m!"Claim: {written}\n{explanation}"
      | none => throwError "Cannot explain this proposition. Use a migration preserves, translates, or commutes with pattern (or its Migration.QueryPreserves, QueryTranslates, Commutes, or CommutesAs primitive), a fresh-run claim (ensures, FreshEnsures or FreshTriple), a Std.Do triple about a Sql program with its standard transformer, or Succeeds."
  | _ => throwUnsupportedSyntax

end Belay.Sqlite
