import Belay.Sqlite.Check.Samples

set_option doc.verso true

/-! Replay preparation for background checking. Data evaluation and model execution use
compiled code within the time limit of the check, and the kernel checks each value. Native translation receives bounded text; explicit replay APIs remain
available for larger scripts and databases. -/

namespace Belay.Sqlite.Check

open Lean Meta Elab Term

/-- Whether construction succeeds without a model restriction or open transaction and yields
exactly the requested raw database. Every step comes from the ordinary model runner. -/
def constructionMatches (statements : List Model.Syntax.Statement) (database : Database.Raw) : Bool :=
  let run := Database.Raw.run {} ⟨statements.map (·, [])⟩
  Belay.Sqlite.List.allOk run.outputs && run.connection.state.snapshot.isNone && run.connection.state.database == database

/-- The database without its triggers: the catalog without the trigger objects, and the rows of
the other objects. -/
def withoutTriggers (database : Database.Raw) : Database.Raw :=
  let kept := database.catalog.zipIdx.filter fun (object, _) => !(object.entry matches .trigger _)
  { catalog := kept.map (·.1), rows := kept.map fun (_, position) => database.rows.getD position [] }

/-- The rows of a database without triggers ({name}`withoutTriggers`) placed back in the catalog
with the triggers: a trigger gets no rows, each other object the next rows in order. -/
def rowsWithTriggers (catalog : Catalog) (rows : List (List Model.Row)) : List (List Model.Row) :=
  match catalog with
  | [] => []
  | object :: objects =>
    if object.entry matches .trigger _ then [] :: rowsWithTriggers objects rows
    else rows.headD [] :: rowsWithTriggers objects rows.tail

/-- Whether the schema statements, then the row statements on the result without its triggers,
succeed without a model restriction or open transaction, keep the catalog, and give exactly the
requested raw database once the triggers are back. This is how SQLite runs a construction whose
rows are inserted with {lit}`.dbconfig enable_trigger off`
({name}`Replay.SchemaConstruction.triggersOff`). -/
def constructionWithoutTriggersMatches (schema rows : List Model.Syntax.Statement) (database : Database.Raw) : Bool :=
  let first := Database.Raw.run {} ⟨schema.map (·, [])⟩
  let built := first.connection.state.database
  let bare := withoutTriggers built
  let second := bare.run ⟨rows.map (·, [])⟩
  let filled := second.connection.state.database
  Belay.Sqlite.List.allOk first.outputs && first.connection.state.snapshot.isNone &&
    Belay.Sqlite.List.allOk second.outputs && second.connection.state.snapshot.isNone &&
    filled.catalog == bare.catalog &&
    ({ built with rows := rowsWithTriggers built.catalog filled.rows } : Database.Raw) == database

/-- Bound native parser/formatter input in the automatic path. Large original texts remain
available to explicit replay; this finite heuristic limit gives no logical conclusion. -/
private def checkTextSize (text : String) : TermElabM Unit := do
  if text.utf8ByteSize > maxReplayBytes then throwError "SQL checking reached its replay text limit"
  checkSystem "SQL replay text"

/-- The statements of construction text, after the size and parameter checks. -/
private def constructionStatements (text : String) : TermElabM (List Model.Syntax.Statement) := do
  checkTextSize text
  let .ok items ← (Replay.translated text : IO _)
    | throwError "database construction cannot be translated"
  checkSystem "SQL replay translation"
  if items.any (fun item => !item.parameters.isEmpty) then
    throwError "database construction has unbound parameters"
  return items.toList.map (·.statement.value)

/-- Reconstruct a database with original metadata, with the schema text of a generated
database ({name}`Replay.schemaRowsSql`), or with SQL printed from the catalog.
The shared formatter receives only checked literal database data and checks resources between
table/row fragments. Its text is an untrusted proposal. Compiled model execution validates the
exact reconstruction ({name}`constructionMatches`, {name}`constructionWithoutTriggersMatches`).
The known value is the database of the expression when the caller has it ({name}`Witness.value`);
with none, the database is evaluated ({name}`databaseValue`). -/
def checkedConstruction (expression : Expr) (known : Option Database := none) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM String := do
  let database ← match known with
    | some database => pure database
    | none => databaseValue expression excluded excludedLocals
  let source ← sourceOf databaseSourceKey expression
  let fromSchema ← match ← sourceOf schemaSourceKey expression with
    | some schema =>
      checkTextSize schema.text
      (Replay.schemaRowsSql schema.text database : IO _)
    | none => pure none
  let validated (matching : Expr) : TermElabM Unit := do
    unless ← dataValue Bool matching excluded excludedLocals do
      throwError "database construction does not reproduce this witness successfully"
  if source.isNone then
    if let some (.triggersOff schema rows) := fromSchema then
      validated (mkApp3 (mkConst ``constructionWithoutTriggersMatches)
        (toExpr (← constructionStatements schema)) (toExpr (← constructionStatements rows)) (toExpr database.raw))
      return (Replay.SchemaConstruction.triggersOff schema rows).text
  let text ← match source, fromSchema with
    | some source, _ => pure (some source.text)
    | none, some construction => pure (some construction.text)
    | none, none =>
      let bytes ← IO.mkRef (0 : Nat)
      Replay.databaseSqlWith (fun fragment => do
        checkSystem "SQL replay formatting"
        bytes.modify (· + fragment.utf8ByteSize)
        if (← bytes.get) > maxReplayBytes then throwError "SQL checking reached its replay text limit") database
  let some text := text | throwError "no SQL construction is available for this database"
  validated (mkApp2 (mkConst ``constructionMatches)
    (toExpr (← constructionStatements text)) (toExpr database.raw))
  return text

/-- The list of rows that compiled code keeps for a bag: compiled code represents a quotient by the
list that made it. -/
private unsafe def bagRowsUnsafe (bag : Model.Bags.Bag (List Value)) : List (List Value) := unsafeCast bag

/-- The list of rows that compiled code keeps for a bag ({lit}`bagRowsUnsafe`). The kernel checks a
decoded value by definitional equality with its term, and two bags of the same rows in different
orders are not definitionally equal. So the term of a bag holds this list, not the sample of the bag
({name}`Model.Bags.Bag.sample`). The logical definition is a default that the compiled code replaces;
a wrong list fails the kernel check. -/
@[implemented_by bagRowsUnsafe] private opaque bagRows (bag : Model.Bags.Bag (List Value)) : List (List Value)

/-- Reify a bag of rows as {name}`Model.Bags.Bag.ofList` of the list that compiled code keeps for it
({lit}`bagRows`). -/
@[instance_reducible] private def bagExprInstance : ToExpr (Model.Bags.Bag (List Value)) where
  toTypeExpr := mkApp (mkConst ``Model.Bags.Bag) (toTypeExpr (List Value))
  toExpr bag := mkApp2 (mkConst ``Model.Bags.Bag.ofList) (toTypeExpr (List Value)) (toExpr (bagRows bag))

/-- Reify outputs as terms, each bag of rows by {lit}`bagExprInstance`. This is a plain value and no
global instance, because exported {name}`ToExpr` instances override the display of a user's
{lit}`#eval`. Bring it into scope with {lit}`let _ := outputExprInstance` where observation data is
decoded. -/
@[instance_reducible] def outputExprInstance : ToExpr Output :=
  let _ := bagExprInstance
  { toTypeExpr := mkConst ``Model.Output
    toExpr := fun
      | .rows result => mkApp (mkConst ``Model.Output.rows) (toExpr result)
      | .done changes => mkApp (mkConst ``Model.Output.done) (toExpr changes)
      | .error code => mkApp (mkConst ``Model.Output.error) (toExpr code)
      | .oneOf results => mkApp (mkConst ``Model.Output.oneOf) (toExpr results)
      | .unmodeled reason => mkApp (mkConst ``Model.Output.unmodeled) (toExpr reason)
      | .permitted result => mkApp (mkConst ``Model.Output.permitted) (toExpr result) }

/-- Prepare the same original-query report as explicit replay, using compiled evaluation
({name}`dataValue`) for the database, script and model observations. Missing source or opaque computation makes
this background attempt unavailable, without changing the explicit certification primitive.
The known value is the database of {lit}`database` when the caller has it; only the construction
uses it ({name}`checkedConstruction`). The observations are computed from the term. -/
def checkedScriptReport (database script : Expr) (known : Option Database := none) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Replay.Report := do
  let construction ← checkedConstruction database known excluded excludedLocals
  let value ← scriptValue script excluded excludedLocals
  let some original ← sourceOf scriptSourceKey script
    | throwError "no original SQL is available for this script"
  checkTextSize original.text
  let source ← Replay.scriptTextOf script value (some original.text)
  checkSystem "SQL replay translation"
  let _ := outputExprInstance
  let errorType := toTypeExpr String
  let resultType := toTypeExpr (List Output)
  let _ : ToExpr (Except String (List Output)) := {
    toTypeExpr := mkApp2 (mkConst ``Except [.zero, .zero]) errorType resultType
    toExpr := fun
      | .ok outputs => mkApp3 (mkConst ``Except.ok [.zero, .zero]) errorType resultType (toExpr outputs)
      | .error reason => mkApp3 (mkConst ``Except.error [.zero, .zero]) errorType resultType (toExpr reason) }
  let observed ← dataValue (Except String (List Output))
    (mkApp2 (mkConst ``Replay.observations) database script) excluded excludedLocals
  let .ok outputs := observed | throwError "SQL replay has an unavailable observation"
  Replay.render construction source outputs

/-! Replay acceptance for a certified candidate. SQL sites come from the original proposition
at its checked inputs; unsupported SQL never falls back to a fictitious plain-Lean query. -/

/-- The note of a report for a program that runs Lean code, for a report that runs the first scripts. -/
def leanCodeNote : String :=
  "The program runs Lean code after the scripts of this replay, so SQLite did not run the whole program. " ++
  "The model's run of the whole program gives the failing result."

/-- The note of a report that builds the database only, for a program with no script to replay. -/
def noScriptNote : String :=
  "The program is Lean code, or it sends no script that this replay can run. The replay builds the database only. " ++
  "The model's run of the program gives the failing result."

/-- The name of the constant that gives a script, possibly applied to its parameter values, for
example {lit}`uniqueEmail`. None for an {lit}`sql` literal, which elaborates to
{name}`Script.mk` or {name}`Script.withValues`, and for any other term. -/
def scriptName (script : Expr) : Option Name :=
  match script.consumeMData.getAppFn.consumeMData with
  | .const name _ => if name == ``Script.mk || name == ``Script.withValues then none else some name
  | _ => none

/-- Reconstruct every recognized query observation in the instantiated claim. A plain Lean
predicate receives only its database reconstruction. SQL outside the supported structural
query/script forms, unavailable observations, or missing original text refuse the report.
The caller separately supplies the certified refutation of the original proposition. -/
def replayClaim (proposition : Expr) (witness : Witness)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) :
    TermElabM (Array Replay.Report) := do
  let sites ← querySites proposition witness.choose witness.database
  if sites.unsupported then throwError "SQL replay is unavailable for this claim's structure"
  if sites.sites.isEmpty then
    unless sites.leanCode || (← sqlMention? proposition (includeSource := false)) == some false do
      throwError "SQL replay could not identify the original query and its database"
    let construction ← checkedConstruction witness.database witness.value excluded excludedLocals
    return #[{ construction, sqlite := construction ++ "\n;\n", note := if sites.leanCode then some noScriptNote else none }]
  let reports ← sites.sites.mapM fun site => do
    let value := if site.database == witness.database then witness.value else none
    let report ← checkedScriptReport site.database site.script value
      (excluded := excluded) (excludedLocals := excludedLocals)
    return { report with label := scriptName site.script }
  return if sites.leanCode then reports.map ({ · with note := some leanCodeNote }) else reports

/-- Raw results of the existing validity-preserving shrinker. The background caller computes
them with compiled code ({name}`dataValue`); every retained proposal still needs a fresh certificate. -/
def smallerData (database : Database) : List Database.Raw :=
  (Sampling.shrinkDatabase database).map (·.raw)

/-- Use the shared validity-preserving database shrinker without changing named inputs or
its environment. These are proposals only; {name}`shrinkCertified` must recertify a retained
candidate. Callers can supply other proposal functions to that primitive. -/
def shrinkProposals (witness : Witness) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM (List Witness) := do
  let smaller ← dataValue (List Database.Raw) (mkApp (mkConst ``smallerData) witness.database)
    excluded excludedLocals
  let schema ← schemaText? witness.database
  return smaller.map fun raw => { witness with database := generatedExpr raw schema, value := none }

/-- The witness with the smallest database that the screen accepts after at most
{lit}`steps` shrink steps ({name}`shrinkScreened`), computed with compiled code. None when the
screen accepts no smaller database. The witness still needs its certificate. -/
def screenedShrinkProposal (witness : Witness) (screen : Screen) (value : Value) (steps : Nat)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) : TermElabM (Option Witness) := do
  let database ← witnessDatabase witness excluded excludedLocals
  let smaller ← awaitCompiled fun _ => shrinkScreened screen value steps database
  if smaller.raw == database.raw then return none
  let schema ← schemaText? witness.database
  return some (witness.generated smaller schema)

end Belay.Sqlite.Check
