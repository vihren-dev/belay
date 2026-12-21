import Belay.Sqlite.Check.ValueInputs
import Belay.Sqlite.Check.Budget
import Belay.Sqlite.Check.Screen
import Belay.Sqlite.Check.ReplayScript

set_option doc.verso true

namespace Belay.Sqlite.Check

open Lean Meta Elab Term

/-- A database exists: the empty one. Compiled evaluation needs it for its result type. -/
instance : Nonempty Database := ⟨Database.empty⟩

/-- Raw database data exists: the data of the empty database. -/
instance : Nonempty Database.Raw := ⟨Database.empty.raw⟩

/-! Databases that a claim names in its own domain. A claim such as "for every database equal to
{lit}`Database.empty`, the program ends well" holds vacuously at every other database, so the default
candidates cannot refute it. The candidate that its premise names can. A claim such as "for every
database with the catalog of {lit}`schema`" names the schema of its candidates. -/

open Lean Meta

/-- The conjuncts of a premise, from left to right; a premise that is no conjunction is its only
one. -/
partial def conjuncts (premise : Expr) : List Expr :=
  match premise.consumeMData.and? with
  | some (left, right) => conjuncts left ++ conjuncts right
  | none => [premise]

/-- The terms that the premises of a claim give for its database binders. The traversal is the one of
{name}`fillValueInputs`: the universal prefix and the bodies of named propositions, up to a query other
than {name}`Succeeds`, whose body quantifies the database under its predicate. The function
{lit}`found?` reads one premise, with the database binders that are in scope; a premise {lit}`p ∧ q`
gives it each conjunct. -/
def domainPremises (found? : Expr → Array FVarId → MetaM (Option Expr)) (proposition : Expr)
    (fuel : Nat := 128) : MetaM (Array Expr) :=
  visit fuel proposition #[] #[]
where
  /-- Walk the claim, remembering the database binders that are in scope and the terms found. -/
  visit : Nat → Expr → Array FVarId → Array Expr → MetaM (Array Expr)
    | 0, _, _, found => pure found
    | fuel + 1, proposition, binders, found => do
      match proposition with
      | .mdata _ body => visit fuel body binders found
      | .letE _ _ input body _ => visit fuel (body.instantiate1 input) binders found
      | .forallE name domain body _ =>
        let domain := (← instantiateMVars domain).headBeta
        let found ← if ← isProp domain then
            pure (found ++ (← (conjuncts domain).filterMapM (found? · binders)).toArray)
          else pure found
        withLocalDeclD name domain fun input => do
          let binders ← if ← isDefEq domain (mkConst ``Database) then pure (binders.push input.fvarId!) else pure binders
          visit fuel (body.instantiate1 input) binders found
      | _ =>
        let head := proposition.getAppFn
        let arguments := proposition.getAppArgs
        -- `Succeeds` is a query, but its body quantifies the database under its predicate.
        if queryNames.any head.isConstOf && !head.isConstOf ``Succeeds then return found
        if head.isLambda then return ← visit fuel (head.beta arguments) binders found
        let .const name levels := head | return found
        let some info := (← getEnv).find? name | return found
        let some body := info.value? | return found
        visit fuel ((body.instantiateLevelParams info.levelParams levels).beta arguments) binders found

/-- The databases that an equality premise of the claim fixes: a premise {lit}`db = d` or {lit}`d = db` of a
database binder {lit}`db`, where {lit}`d` mentions no binder of the claim ({name}`domainPremises`). The
databases are proposals only: refuting with one still decides the premise and the conclusion in the kernel,
so a wrong proposal cannot refute a claim. -/
def domainDatabases (proposition : Expr) (fuel : Nat := 128) : MetaM (Array Expr) :=
  domainPremises fixedDatabase? proposition fuel
where
  /-- The database that the premise fixes, when it is an equality between a database binder and a term that
  mentions no local variable. -/
  fixedDatabase? (premise : Expr) (binders : Array FVarId) : MetaM (Option Expr) := do
    let some (type, left, right) := premise.eq? | return none
    unless ← isDefEq type (mkConst ``Database) do return none
    let closed (term : Expr) : Bool := !term.hasFVar
    return match left, right with
      | .fvar id, term => if binders.contains id && closed term then some term else none
      | term, .fvar id => if binders.contains id && closed term then some term else none
      | _, _ => none

/-- The schema databases that a premise {lit}`db.HasCatalog schema` ({name}`Database.HasCatalog`) of a
database binder {lit}`db` names, where {lit}`schema` mentions no binder of the claim
({name}`domainPremises`). The search uses the first one as the schema of its candidates. It is a proposal
only, as the databases of {name}`domainDatabases` are. -/
def domainSchemas (proposition : Expr) (fuel : Nat := 128) : MetaM (Array Expr) :=
  domainPremises catalogSchema? proposition fuel
where
  /-- The schema of a {name}`Database.HasCatalog` premise of a database binder. -/
  catalogSchema? (premise : Expr) (binders : Array FVarId) : MetaM (Option Expr) := do
    unless premise.isAppOfArity ``Database.HasCatalog 2 do return none
    let arguments := premise.getAppArgs
    let .fvar id := arguments[0]! | return none
    let schema := arguments[1]!
    return if binders.contains id && !schema.hasFVar then some schema else none

/-! Data for background SQL checks. Compiled code computes each value under the time limit of
the check, and the kernel checks it against the original expression. -/

/-- Reject a reified value with more than {name}`maxDataNodes` nodes or {name}`maxLiteralBytes`
literal bytes. The limit keeps the kernel check and the replay of the value small; a value that
is too large leaves the background check inconclusive, and the explicit witness primitives
remain available. -/
def checkDataSize (value : Expr) : MetaM Unit := do
  let mut pending := #[value]
  let mut literalBytes := 0
  for _ in List.range maxDataNodes do
    if pending.isEmpty then return
    let current := pending.back!
    pending := pending.pop
    match current with
    | .lit (.strVal text) => literalBytes := literalBytes + text.utf8ByteSize
    | .lit (.natVal number) => literalBytes := literalBytes + number.log2 / 8 + 1
    | .app function argument => pending := (pending.push function).push argument
    | .mdata _ body => pending := pending.push body
    | _ => pure ()
    if literalBytes > maxLiteralBytes then throwError "SQL checking reached its literal byte limit"
  unless pending.isEmpty do throwError "SQL checking reached its literal data limit"

/-- Compute data with compiled code ({name}`compiledValue`) and kernel-check equality with the
original expression. Use this for owned sampling, shrinking and model-observation computations.
A compiled implementation that differs from its definition cannot change the result: the closure
check refuses it, and the kernel compares the value with the expression. -/
def dataValue (α : Type) [ToExpr α] [Nonempty α] (expression : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM α := do
  auditDependencies #[expression] excluded excludedLocals
  let value ← compiledValue α (toTypeExpr α) expression
  let literal := toExpr value
  checkDataSize literal
  discard <| certify (← mkEq expression literal) (← mkEqRefl literal) excluded excludedLocals
  return value

/-- Obtain a database with compiled code ({name}`compiledValue`). Its exact raw catalog and rows
are checked against the original term in the kernel. Use the explicit witness primitive when
the background data limit is too small for a supplied database. -/
def databaseValue (expression : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Database := do
  auditDependencies #[expression] excluded excludedLocals
  checkWithKernel (mkApp2 (mkConst ``id [Level.one]) (mkConst ``Database) expression)
  let value ← compiledValue Database (mkConst ``Database) expression
  let literal := toExpr value.raw
  checkDataSize literal
  let projection := mkApp (mkConst ``Database.raw) expression
  discard <| certify (← mkEq projection literal) (← mkEqRefl literal) excluded excludedLocals
  return value

/-- Obtain a script with compiled code ({name}`dataValue`), retaining
its actual bindings. Equality is checked against the supplied statement projection; source
annotations only recover the text later. -/
def scriptValue (expression : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Script := do
  let statements ← dataValue (List (Model.Syntax.Statement × List Value))
    (mkApp (mkConst ``Script.statements) expression) excluded excludedLocals
  return ⟨statements⟩

/-- The start database and the script of a database term that is the database at the end of a
run of a script, {lit}`(start.run script env).db`, through at most {name}`sourceUnfoldings` definition
unfoldings, as in {name}`sourceOf`. None for other terms. -/
def runParts? (database : Expr) (fuel : Nat := sourceUnfoldings) : MetaM (Option (Expr × Expr)) := do
  let rec visit : Nat → Expr → MetaM (Option (Expr × Expr))
    | 0, _ => pure none
    | fuel + 1, current => do
      let current := current.consumeMData
      if current.isAppOfArity ``Run.db 2 then
        let run := current.appArg!.consumeMData
        if run.isAppOfArity ``Database.run 6 && (run.getArg! 0).isConstOf ``Script then
          return some (run.getArg! 3, run.getArg! 4)
      let some unfolded ← unfoldDefinition? current | return none
      visit fuel unfolded
  visit fuel database

/-- The SQL text of a database term's schema: the source of a {lit}`db!` constant, the schema
text of a database that the checker generated ({name}`schemaSourceKey`), or, for the database
at the end of a run of a script with SQL text ({lit}`sql`, {lit}`sql!` or {lit}`sql_file`), the
text of the start database, a line with {lit}`;`, and the text of the script ({name}`runParts?`). The
line ends a last statement of the start text without its semicolon; an empty statement changes nothing.
The start database {name}`Database.empty` has the empty text. None for other terms: a computed
database without SQL text, which the search cannot replay. The text is a proposal; the replay
checks that it builds the database ({lit}`constructionMatches`). -/
partial def schemaText? (database : Expr) : MetaM (Option String) := do
  if let some source ← sourceOf databaseSourceKey database then return some source.text
  if let some source ← sourceOf schemaSourceKey database then return some source.text
  let some (start, script) ← runParts? database | return none
  let some scriptText := (← sourceOf scriptSourceKey script).map (·.text) | return none
  if start.consumeMData.isConstOf ``Database.empty then return some scriptText
  return (← schemaText? start).map (· ++ "\n;\n" ++ scriptText)

/-- The term of a generated database, with the SQL text of its schema when there is one, so
that its replay can build it from that text ({lit}`Replay.schemaRowsSql`). -/
def generatedExpr (raw : Database.Raw) (schema : Option String) : Expr :=
  match schema with
  | some text => withSchemaText text (databaseExpr raw)
  | none => databaseExpr raw

/-- The witness with a generated database ({name}`generatedExpr`) that carries its value
({name}`Witness.value`). -/
def Witness.generated (witness : Witness) (database : Database) (schema : Option String) : Witness :=
  { witness with database := generatedExpr database.raw schema, value := some database }

/-- The database value of a witness: the value that it carries ({name}`Witness.value`), else the
checked compiled value of its term ({name}`databaseValue`). -/
def witnessDatabase (witness : Witness) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Database :=
  match witness.value with
  | some database => pure database
  | none => databaseValue witness.database excluded excludedLocals

end Belay.Sqlite.Check
