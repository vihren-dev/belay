import Belay.Sqlite.Program.ScriptTerms
import Belay.Sqlite.Program.Editor

set_option doc.verso true

namespace Belay.Sqlite

open Lean Elab Term Meta

/-- The error of a parameter in the text of {lit}`db!`: the database literal has no arguments, so
the parameter has no value. -/
def parameterDiagnostic (parameter : Translation.Parameter) : Diagnostic :=
  { start := parameter.start, stop := parameter.stop,
    message := s!"the parameter {parameter.text} has no value, because db! has no arguments; " ++
      "write the value in the SQL text in place of the parameter" }

open Lean Elab Term Meta

/-- A database term that Lean evaluated while the file elaborates: the closed term and its value.
The editor reads the origin of the tables from the term ({lit}`originsOf`). -/
structure EvaluatedDatabase where
  /-- The closed term of the database after the elaboration. -/
  term : Expr
  /-- The value of the term. -/
  value : Database

open Lean Elab Term Meta

/-- The term of the database: {name}`Database.mk` of the literal of the model database and of
the proof {lit}`of_decide_eq_true (Eq.refl true)`, so the kernel decides {name}`Database.Valid`
for the literal when it checks the term. -/
def databaseExpr (raw : Database.Raw) : Expr :=
  let literal := toExpr raw
  let pinned := Lean.mkConst ``Profile.pinned
  let valid := mkApp2 (Lean.mkConst ``Belay.Sqlite.Model.Database.Valid) pinned literal
  let decision := mkApp2 (Lean.mkConst ``Belay.Sqlite.Model.Database.decidableValid) pinned literal
  let decided := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  mkApp2 (Lean.mkConst ``Database.mk) literal (mkApp3 (Lean.mkConst ``of_decide_eq_true) valid decision decided)

/-- The message of a database that the text builds and that is not valid, with the atom of
{name}`Database.Valid` that fails ({name}`Belay.Sqlite.Model.ValidityAtom.name`). -/
def invalidDatabaseMessage (atom : Belay.Sqlite.Model.ValidityAtom) : String :=
  s!"the database that db! builds is not valid: {atom.name} does not hold. The model's " ++
    "statements keep a database valid, so this is a defect of the model; report the SQL text " ++
    "to the maintainers of the model"

/-- The term of the database that a text builds with no error: {name}`databaseExpr` for a
valid database, or the error {name}`invalidDatabaseMessage` with the first atom that fails
({name}`Belay.Sqlite.Model.Database.failingAtom?`). The kernel decides
{name}`Belay.Sqlite.Model.Database.Valid` again when it checks the term. -/
def databaseTerm (raw : Database.Raw) : Except String Expr :=
  match raw.failingAtom? Profile.pinned with
  | some atom => .error (invalidDatabaseMessage atom)
  | none => .ok (databaseExpr raw)

/-! The value of a database term while the file elaborates, so that {lit}`sql! db r"..."` can
resolve its text against the catalog of {lit}`db`. Lean evaluates the term with its compiled
code. A term with a variable has no value at that time, and a term with an error already shows
that error. -/

/-- The value of a closed term of type {name}`Database`, which Lean's compiled code computes
({name}`Lean.Meta.evalExpr`). It is unsafe because Lean cannot check that the value has the
type. -/
unsafe def evaluateDatabaseExprUnsafe (value : Expr) : TermElabM Database :=
  evalExpr Database (mkConst ``Database) value

/-- The value of a closed term of type {name}`Database`, with the unsafe evaluation
({name}`evaluateDatabaseExprUnsafe`) as its implementation. -/
@[implemented_by evaluateDatabaseExprUnsafe]
opaque evaluateDatabaseExpr (value : Expr) : TermElabM Database

/-- The constants that the term uses, and, for each constant of the file that elaborates, the
constants that its value uses, each one once. A definition of an imported module compiled with no
error, so the search does not look into it. For example, for the term {lit}`wrap` with
{lit}`def wrap : Database := failed`, it gives {lit}`wrap` and {lit}`failed`, and then the
constants of {lit}`failed`. -/
def reachedConstants (value : Expr) : TermElabM (Array Name) := do
  let environment ← getEnv
  let mut pending := value.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut reached := #[]
  repeat
    match pending with
    | [] => break
    | name :: rest =>
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      reached := reached.push name
      if (environment.getModuleIdxFor? name).isNone then
        if let some body := (environment.find? name).bind (·.value?) then
          pending := body.getUsedConstants.toList ++ pending
  return reached

/-- Whether the definition of the name has an error, which Lean showed where it is defined: its
value holds the {lit}`sorry` that Lean puts in place of a term with an error. A {lit}`sorry`
that the user writes is not such a {lit}`sorry`. -/
def failedDefinition (environment : Environment) (name : Name) : Bool :=
  ((environment.find? name).bind (·.value?)).any (·.hasSyntheticSorry)

/-- Elaborate the term as a {name}`Database` and give its term and value. It gives
{lean}`(none : Option EvaluatedDatabase)`, without a new error, when the term has an error or uses a
definition with an error, also through a local definition or other definitions of the file ({name}`reachedConstants`,
{name}`failedDefinition`), because Lean already shows that error. It is an error at the term
when the term depends on a variable, when it is not fully known, when it uses a noncomputable
definition, or when Lean cannot evaluate it. -/
def evaluateDatabase (term : Syntax) : TermElabM (Option EvaluatedDatabase) := do
  let value ← elabTermEnsuringType term (mkConst ``Database)
  synthesizeSyntheticMVarsNoPostponing
  let value ← zetaReduce (← instantiateMVars value)
  let environment ← getEnv
  let reached ← reachedConstants value
  if value.hasSyntheticSorry || reached.any (failedDefinition environment) then return none
  if value.hasFVar then
    throwErrorAt term "sql! resolves against the value of the database, but the database term \
      depends on a variable and has no value while the file elaborates; use sql, which resolves \
      when it runs, or a database defined earlier in the file"
  if value.hasMVar then
    throwErrorAt term "sql! needs the database term to be fully known while the file elaborates; \
      use a database defined earlier in the file"
  if let some name := reached.find? (isNoncomputable environment) then
    throwErrorAt term m!"sql! cannot compute the database, because it uses the noncomputable \
      definition {name}; use sql, which resolves when it runs, or a database that Lean can compute"
  try return some { term := value, value := ← evaluateDatabaseExpr value }
  catch error =>
    throwErrorAt term m!"sql! could not evaluate the database term: {error.toMessageData}; \
      use sql, which resolves when it runs, or a database that Lean can compute"

/-! {lit}`db! r"..."`: the database that the SQL text builds on the empty database while the file
elaborates. Each statement that fails, and the statement that ends the run, is an elaboration
error at its position in the text. The term holds the database as a literal and the decision of
{lit}`Database.Valid` for it, which the kernel checks. -/

/-- Elaborate {lit}`db! "SQL"`: translate the text, give an error at each parameter
({name}`parameterDiagnostic`), or else run the text on the empty database and log each error
of {name}`runDiagnostics` at its range of the text ({name}`textRange`). After an error, the term
is a {lit}`sorry` that Lean shows no second error for. Otherwise the term is
{name}`databaseTerm` of the database, and its error is an error at the literal. A successful value retains its source text as
replay metadata, which replay consumers validate against the actual database. It also records, for the
declaration that holds the term, where each table of the final catalog is created
({name}`registerTableOrigins`), outside the value, and gives the table names editor information with the
rows that the run reached ({name}`executedContexts`) and warns about a statement with several permitted
results or an {lit}`INSERT ... SELECT` that depends on an order ({name}`orderRunWarnings`). When the text has an error, the names still get their
information up to the statement that failed, so that an unknown name gets its corrections. -/
@[term_elab dbBangTerm]
def elabDbBang : TermElab := fun term _ => do
  let literal := term[1]
  let some text := literal.isStrLit? | throwUnsupportedSyntax
  let items ← literalStatements literal
  let statements := items.toList.map (·.statement)
  let parameters := items.toList.flatMap (·.parameters)
  let (diagnostics, connection) := if parameters.isEmpty then runDiagnostics text.toUTF8 statements
    else (parameters.map parameterDiagnostic, Database.empty.raw.connection)
  for diagnostic in diagnostics do
    logErrorAt (textRange literal text diagnostic.start diagnostic.stop) diagnostic.message
  let (contexts, outputs) := executedContexts 0 Database.empty.raw.connection statements
  if !diagnostics.isEmpty then
    if parameters.isEmpty then emitSqlEditorInfo (.literal literal text) statements {} contexts
    return ← mkLabeledSorry (mkConst ``Database) (synthetic := true) (unique := false)
  match databaseTerm connection.state.database with
  | .error message => throwErrorAt literal message
  | .ok database =>
    registerTableOrigins (.literal literal text) statements connection.state.database.catalog database
    emitSqlEditorInfo (.literal literal text) statements {} contexts
    logOrderWarnings literal text (orderRunWarnings statements outputs)
    return withSource databaseSourceKey literal text (← getFileName) database

end Belay.Sqlite
