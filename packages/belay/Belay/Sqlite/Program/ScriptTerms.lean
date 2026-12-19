import Belay.Sqlite.Program.Script
import Belay.Sqlite.Program.EditorMetadata
import Belay.Sqlite.Syntax.LiteralForms

set_option doc.verso true

namespace Belay.Sqlite

open Lean

/-- The metadata key for an SQL script's original literal text. -/
def scriptSourceKey : Name := `Belay.Sqlite.source.script

/-- The metadata key for a database construction's original literal text. -/
def databaseSourceKey : Name := `Belay.Sqlite.source.database

/-- The metadata key for the original literal syntax, retaining its source range. -/
def sourceRangeKey : Name := `Belay.Sqlite.source.range

/-- The metadata key for the file containing the original SQL literal. -/
def sourceFileKey : Name := `Belay.Sqlite.source.file

/-- Attach text and source range to an expression as definitionally irrelevant metadata.
Use {name}`scriptSourceKey` for a script and {name}`databaseSourceKey` for a database.
The text is a hint, not evidence that the expression has any particular value. -/
def withSource (key : Name) (literal : Syntax) (text fileName : String) (expression : Expr) : Expr :=
  mkMData (((KVMap.empty.insert key (.ofString text)).insert sourceRangeKey (.ofSyntax literal)).insert
    sourceFileKey (.ofString fileName)) expression

/-! {lit}`sql r"..."` (ADR 0017, D3 and D4): a {lit}`Script` of the statements of the SQL text,
which the translation reads while the file elaborates. SQL that SQLite's grammar rejects, and a
form that the translation refuses, is an elaboration error at its position in the text. The
term does not resolve the statements; each one resolves when it runs. A parameter {lit}`$x` is
the Lean variable {lit}`x`, and every other parameter makes the term a function of
{lit}`Value` arguments ({lit}`Belay/Sqlite/Syntax/Literals.lean`). -/

open Lean Elab Term Meta

/-- The statements of the SQL text with their ranges and parameter tokens, translated with the
grammar of the default release, or the refusal. -/
def translateText (text : String) :
    IO (Except Translation.Refusal (Array Translation.ParameterizedStatement)) := do
  let grammar ← IO.ofExcept ((selectGrammar (← loadedMetadata) Release.default).mapError IO.userError)
  Translation.translate grammar text.toUTF8

/-- The statements of the literal's SQL text, or an error at the position where SQLite's grammar
rejects the text or the translation refuses a form. -/
def literalStatements (literal : Syntax) : TermElabM (Array Translation.ParameterizedStatement) := do
  let some text := literal.isStrLit? | throwUnsupportedSyntax
  match ← (translateText text : IO _) with
  | .ok items => return items
  | .error refusal =>
    throwErrorAt (textRange literal text refusal.start (max refusal.stop (refusal.start + 1))) refusal.message

/-- The term of the script of the statements, each with no values: the script that
{lit}`Script.withValues` binds in the term of a text with parameters ({lit}`scriptTerm`). -/
def scriptExpr (items : Array Translation.ParameterizedStatement) : Expr :=
  mkApp (mkConst ``Script.mk) (toExpr (items.toList.map fun item => (item.statement.value, ([] : List Belay.Sqlite.Model.Value))))

/-- The type {lit}`Value` of the model, which every parameter's value has. -/
def valueType : Expr := Lean.mkConst ``Belay.Sqlite.Model.Value

/-- The original Lean expression and the coerced {lit}`Value` of a parameter {lit}`$x`.
Elaboration happens where the script is and outside its generated arguments, so editor
information retains the captured expression's original type. An error is at
the parameter in the SQL text ({name}`textRange`): a name that does not resolve, and a type
without a coercion to {lit}`Value`. -/
def variableValue (literal : Syntax) (text : String) (name : String) (parameter : Translation.Parameter) :
    TermElabM (Expr × Expr) := do
  let ref := textRange literal text parameter.start parameter.stop
  let value ← try
      let value ← withoutErrToSorry <| elabTerm (mkIdentFrom ref (Name.mkSimple name)) none
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars value
    catch error =>
      throwErrorAt ref m!"the parameter {parameter.text} is the Lean variable {name}, and Lean cannot elaborate it: {error.toMessageData}\nDeclare a variable {name}, or write :{name} to make {name} an argument of the script"
  let type ← instantiateMVars (← inferType value)
  try withRef ref do
      let coerced ← ensureHasType valueType value
      synthesizeSyntheticMVarsNoPostponing
      return (value, ← instantiateMVars coerced)
  catch _ =>
    throwErrorAt ref m!"the parameter {parameter.text} is the Lean variable {name} of type {type}, which has no coercion to Value; give {name} the type Value, String or Int64, or convert it to a Value"

/-- Construct the script function from a checked parameter plan and its captured variable
values, each with its original Lean expression and its coerced {lit}`Value` ({name}`variableValue`).
Inline and file SQL use the same numbering, sparse NULL slots and lambda construction. The caller
supplies source metadata through {lit}`annotate`; it does not change the value. With an editor
source ({name}`SqlEditorSource`), the parameters in the SQL text get editor information; a file
script has none, because its text is not a Lean literal. -/
def scriptTermFromPlan (items : Array Translation.ParameterizedStatement) (plan : ParameterPlan)
    (variables : List (ParameterSource × Expr × Expr)) (editor? : Option SqlEditorSource)
    (annotate : Expr → Expr) : TermElabM Expr := do
  let script := scriptExpr items
  if plan.slots.all (·.isEmpty) then return annotate script
  withLocalDeclsDND (plan.arguments.map fun name => (Name.mkSimple name, valueType)).toArray fun arguments => do
    let argumentSources := (plan.arguments.map ParameterSource.argument).zip arguments.toList
    let sources := variables.map (fun (source, _, value) => (source, value)) ++ argumentSources
    if let some editor := editor? then
      emitSqlParameterInfo editor items plan
        (variables.map (fun (source, original, _) => (source, original)) ++ argumentSources)
    let null := Lean.mkConst ``Belay.Sqlite.Model.Value.null
    -- Each source of a slot is in `sources`: the plan adds a variable or an argument for each one.
    let slotValue : Slot → Expr
      | .null => null
      | .source source => (sources.lookup source).getD null
    let lists ← mkListLit (mkApp (Lean.mkConst ``List [Level.zero]) valueType)
      (← plan.slots.mapM fun slots => mkListLit valueType (slots.map slotValue))
    mkLambdaFVars arguments (annotate (mkApp2 (Lean.mkConst ``Script.withValues) script lists))

/-- The inline script term, with dollar variables captured from Lean and all other parameters
as arguments in first-appearance order. Numbered gaps bind NULL. Plan and variable errors point
into the SQL literal. The term retains source metadata; replay checks it against the actual
statements and bindings. File elaboration uses the same {name}`scriptTermFromPlan` constructor.
The term also logs the risk warnings of statements that take rows by {lit}`LIMIT` without
{lit}`ORDER BY` ({name}`orderRiskWarnings`), because it does not run them. -/
def scriptTerm (literal : Syntax) (text : String) (items : Array Translation.ParameterizedStatement) :
    TermElabM Expr := do
  logOrderWarnings literal text (orderRiskWarnings (items.toList.map (·.statement)))
  let plan ← match planParameters (items.toList.map (·.parameters)) with
    | .ok plan => pure plan
    | .error diagnostic => throwErrorAt (textRange literal text diagnostic.start diagnostic.stop) diagnostic.message
  let variables ← plan.variables.mapM fun (name, parameter) => do
    return (ParameterSource.variable name, ← variableValue literal text name parameter)
  let fileName ← getFileName
  scriptTermFromPlan items plan variables (some (.literal literal text))
    (withSource scriptSourceKey literal text fileName)

/-- Elaborate {lit}`sql "SQL"` to the script of its statements ({name}`scriptTerm`). -/
@[term_elab sqlTerm]
def elabSql : TermElab := fun term _ => do
  let literal := term[1]
  let some text := literal.isStrLit? | throwUnsupportedSyntax
  scriptTerm literal text (← literalStatements literal)

/-! Source hints for SQL search and replay. Lean expression metadata preserves literal text
and positions across named definitions without changing a script or database's meaning.
Consumers must validate the text against the actual value before presenting a replay. -/

/-- The metadata key for the SQL text of a database's schema, on a database that the checker
generated on the schema of a {lit}`db!` constant. The text can also have rows, which the
construction of the generated database leaves out. -/
def schemaSourceKey : Name := `Belay.Sqlite.source.schema

/-- Attach the SQL text of a database's schema ({name}`schemaSourceKey`) to a generated
database as definitionally irrelevant metadata. The text is a hint for the construction of a
replay, which validates it. -/
def withSchemaText (text : String) (expression : Expr) : Expr :=
  mkMData (KVMap.empty.insert schemaSourceKey (.ofString text)) expression

/-- Original literal text and range recovered from an annotation. A caller must retranslate
or execute the text and compare it with the represented script or database before replay. -/
structure SourceText where
  /-- The decoded text of the SQL literal. -/
  text : String
  /-- The original literal syntax; imported definitions can refer to another source file. -/
  literal : Syntax
  /-- The source file for the literal range; it may differ from the current consumer file. -/
  fileName : String
  /-- The annotated value expression, whose actual value must agree with the text. -/
  expression : Expr

/-- Read the outer annotation for the selected script/database key. Missing annotations
return none, so handwritten values remain usable through explicit replay or schema inputs. -/
def sourceText? (key : Name) : Expr → Option SourceText
  | .mdata data expression => do
    let text ← data.get? (α := String) key
    pure { text, literal := data.getSyntax sourceRangeKey, fileName := data.getString sourceFileKey, expression }
  | _ => none

/-- The number of definition unfoldings that a search for the SQL text of a term makes before it gives up.
128 covers the definitions of a project, which name each other a few levels deep. -/
def sourceUnfoldings : Nat := 128

/-- Recover source through a finite number of named-definition and lambda expansions.
The returned expression is the supplied value, including parameter applications and explicit
rebinding. Text remains a hint; callers must validate it against that complete expression.
Use an explicit text input when the default {name}`sourceUnfoldings` expansions cannot recover a source. -/
def sourceOf (key : Name) (expression : Expr) (fuel : Nat := sourceUnfoldings) : MetaM (Option SourceText) := do
  let rec visit : Nat → Expr → MetaM (Option SourceText)
    | 0, _ => pure none
    | fuel + 1, current => do
      if let some source := sourceText? key current then return some { source with expression }
      match current with
      | .mdata _ body => visit fuel body
      | .letE _ _ value body _ => visit fuel (body.instantiate1 value)
      | _ =>
        let head := current.getAppFn
        let arguments := current.getAppArgs
        if head.isLambda then return ← visit fuel (head.beta arguments)
        if head.isConstOf ``Script.withValues && !arguments.isEmpty then
          return ← visit fuel (arguments[0]!)
        let .const name levels := head | return none
        let some info := (← getEnv).find? name | return none
        let some body := info.value? | return none
        visit fuel ((body.instantiateLevelParams info.levelParams levels).beta arguments)
  visit fuel expression

end Belay.Sqlite
