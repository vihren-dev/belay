import Belay.Sqlite.Program.Database
import Belay.Sqlite.Check.DocReport

set_option doc.verso true

namespace Belay.Sqlite.SqlDoc

open Translation Belay.Sqlite

/-- The header options of a block. A parameter with one of these names cannot be bound by name,
because the header argument of that name has another meaning. -/
def reservedNames : List String := ["db", "env", "values", "expected", "error"]

/-- Where a problem is shown. -/
inductive Place where
  /-- A byte range of the SQL text of the block. -/
  | sql (start stop : Nat)
  /-- The header argument with the name. -/
  | header (name : String)
  deriving Repr, BEq

/-- Something the user must change: where it is, and what to do. -/
structure Problem where
  /-- Where the problem is shown. -/
  place : Place
  /-- What is wrong and what the user can do. -/
  message : String
  deriving Repr, BEq

/-- The header argument that binds a parameter, or the problem at the parameter when its name
cannot be a header argument. {lit}`?` and {lit}`?NNN` give {lit}`p` and the number, as in a
{lit}`sql` term. -/
def bindingName (parameter : Parameter) : Except Problem String :=
  let place := Place.sql parameter.start parameter.stop
  match parameter.text.toList with
  | '?' :: _ => .ok s!"p{parameter.number}"
  | _ :: name =>
    if isLeanIdentifier (String.ofList name) then .ok (String.ofList name)
    else .error { place, message := s!"the parameter {parameter.text} has a name that a header argument cannot have; bind the parameters of this block with the explicit list (values := ...)" }
  | [] => .ok s!"p{parameter.number}"

/-- The problem of a parameter whose name is a header option. -/
def reservedProblem (parameter : Parameter) (name : String) : Problem :=
  { place := .sql parameter.start parameter.stop,
    message := s!"the parameter {parameter.text} has the name {name} of a header option, so a header argument cannot bind it; bind the parameters of this block with the explicit list (values := ...)" }

/-- The names that the parameters need, each with the first parameter in text order that gives it,
or the problems of parameters whose names cannot be bound by name. -/
def requiredNames (parameters : List Parameter) : Except (List Problem) (List (String × Parameter)) :=
  let named := parameters.map fun parameter => (parameter, bindingName parameter)
  let problems := named.filterMap fun (parameter, name) => match name with
    | .error problem => some problem
    | .ok name => if reservedNames.contains name then some (reservedProblem parameter name) else none
  if problems.isEmpty then
    .ok (named.foldl (fun found (parameter, name) => match name with
      | .ok name => if found.any (·.1 == name) then found else found ++ [(name, parameter)]
      | .error _ => found) [])
  else .error problems

/-- The plan of a block that binds its parameters by name, or the problems with its parameters
and the header arguments. {lit}`supplied` is the names of the header arguments that are not
options. A parameter without a header argument is a problem at the parameter, and a header
argument that no parameter needs is a problem at the argument. -/
def namedPlan (statements : List (List Parameter)) (supplied : List String) :
    Except (List Problem) ParameterPlan := do
  let required ← requiredNames statements.flatten
  let plan ← match planParameters statements .file with
    | .ok plan => pure plan
    | .error diagnostic =>
      let hint := "; or bind the parameters of this block with the explicit list (values := ...)"
      throw [{ place := .sql diagnostic.start diagnostic.stop, message := diagnostic.message ++ hint }]
  let missing := required.filterMap fun (name, parameter) =>
    if supplied.contains name then none
    else some ({ place := Place.sql parameter.start parameter.stop,
                 message := s!"the parameter {parameter.text} has no value; add the header argument ({name} := value) to the block" } : Problem)
  let unused := (supplied.eraseDups.filter fun name => !required.any (·.1 == name)).map fun name =>
    ({ place := Place.header name,
       message := s!"the header argument {name} binds no parameter of the SQL; remove it, or write a parameter with that name" } : Problem)
  if missing.isEmpty && unused.isEmpty then pure plan else throw (missing ++ unused)

/-- The largest parameter number of a statement, or 0 for a statement without parameters. -/
def largestNumber (parameters : List Parameter) : Nat :=
  parameters.foldl (fun largest parameter => max largest parameter.number) 0

open Lean Elab Term Meta Belay.Sqlite

/-- The name in a header argument that must be a definition, or an error at the argument. -/
def definitionName (option : String) (argument : Doc.DocArg) : TermElabM Syntax :=
  match argument with
  | .ident name => pure name
  | other => throwErrorAt other.syntax
      m!"the header option {option} takes the name of a closed definition; write ({option} := name)"

open Lean Elab Term Meta Belay.Sqlite

/-- The type {lit}`List Output`, the complete observation of a script. -/
def outputsType : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``Output)

end Belay.Sqlite.SqlDoc

/-! Closed Lean values in the header of a checked SQL documentation block. A block runs while
the file elaborates, so each value it names must be known at that time: a definition of the file
or of an import, not a variable of the declaration that the docstring belongs to. -/

namespace Belay.Sqlite.SqlDoc

open Lean Elab Term Meta Belay.Sqlite

/-- The value of a closed term of the type, which Lean's compiled code computes
({name}`Lean.Meta.evalExpr`). It is unsafe because Lean cannot check that the value has the
type. -/
unsafe def evaluateClosedUnsafe (α : Type) [Nonempty α] (type value : Expr) : TermElabM α :=
  evalExpr α type value

/-- The value of a closed term of the type, with the unsafe evaluation
({name}`evaluateClosedUnsafe`) as its implementation. -/
@[implemented_by evaluateClosedUnsafe]
opaque evaluateClosed (α : Type) [Nonempty α] (type value : Expr) : TermElabM α

/-- Elaborate the term at the type and give its value, as {name}`evaluateDatabase` does for a
database. It gives {lean}`(none : Option Nat)`, without a new error, when the term
has an error or uses a definition with an error, because Lean already shows that error. It is an
error at the term, which names {lit}`what` the term is for, when the term depends on a variable,
is not fully known, uses a noncomputable definition, or cannot be evaluated. -/
def closedValue (α : Type) [Nonempty α] (what : String) (type : Expr) (term : Syntax) :
    TermElabM (Option α) := do
  let value ← elabTermEnsuringType term type
  synthesizeSyntheticMVarsNoPostponing
  let value ← zetaReduce (← instantiateMVars value)
  let environment ← getEnv
  let reached ← reachedConstants value
  if value.hasSyntheticSorry || reached.any (failedDefinition environment) then return none
  if value.hasFVar then
    throwErrorAt term "the {what} depends on a variable, and has no value while the file \
      elaborates; use a definition of the file or of an import, and not a variable of the \
      declaration that this documentation belongs to"
  if value.hasMVar then
    throwErrorAt term "the {what} is not fully known while the file elaborates; use a \
      definition with its type written"
  if let some name := reached.find? (isNoncomputable environment) then
    throwErrorAt term m!"the {what} uses the noncomputable definition {name}, which has no value \
      while the file elaborates; use a definition that Lean can compute"
  try some <$> evaluateClosed α type value
  catch error =>
    throwErrorAt term m!"Lean could not evaluate the {what}: {error.toMessageData}\nUse a closed \
      definition that Lean can compute"

/-- The type {lit}`Value`. -/
def valueType : Expr := mkConst ``Belay.Sqlite.Model.Value

/-- The type {lit}`List (List Value)`, the values of the parameters of each statement. -/
def valueListsType : Expr :=
  mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``List [Level.zero]) valueType)

/-- A value exists, which the evaluation of a closed {lit}`Value` needs. -/
local instance : Nonempty Belay.Sqlite.Model.Value := ⟨.null⟩

/-- The value of a header argument: a number is an INTEGER, a string is TEXT, and a name is a
closed {lit}`Value` definition, or a definition that coerces to one. It is absent when the
definition has an error that Lean already shows. -/
def valueOfArgument (argument : Doc.DocArg) : TermElabM (Option Belay.Sqlite.Model.Value) :=
  match argument with
  | .num literal => pure (some (.integer literal.getNat))
  | .str literal => pure (some (.text literal.getString.toUTF8.toList))
  | .ident name => closedValue _ "value" valueType name

end Belay.Sqlite.SqlDoc

/-! The values of the parameters of a checked SQL documentation block. A block binds its
parameters in one of two ways. With named bindings, each parameter name is a header argument,
and the shared parameter plan in file mode decides the numbers. A {lit}`$name` is an argument like
the others and never a Lean variable, and {lit}`:a` and {lit}`?1` bind as in a {lit}`sql` term. With the explicit list, the header gives one list of values for each
statement and no name is needed. This module decides what is wrong with the inputs, as problems at the
SQL token or the header argument that the user can change. It does not elaborate Lean terms. -/

namespace Belay.Sqlite.SqlDoc

open Translation Belay.Sqlite

/-- The values of the statements for a plan: the value that {lit}`lookup` gives for the name of
each slot, or NULL for a slot that no parameter uses. -/
def planValues (plan : ParameterPlan) (lookup : String → Option Value) : List (List Value) :=
  plan.slots.map fun slots => slots.map fun
    | .null => Value.null
    | .source source => (lookup source.name).getD Value.null

/-- The problems of an explicit list of values: one list for each statement, and in each list one
value for each number from 1 to the largest number of the statement. A shorter list would bind
NULL by accident, and a longer one binds a number that the statement does not have, which
SQLite refuses. A number that no parameter uses takes any value, and NULL is the usual one. -/
def explicitProblems (statements : List (List Parameter)) (values : List (List Value)) : List Problem :=
  let header := Place.header "values"
  if statements.length != values.length then
    [{ place := header,
       message := s!"the list (values := ...) has {values.length} lists and the SQL has {statements.length} statements; give one list for each statement, and the empty list for a statement without parameters" }]
  else
    (statements.zip values).zipIdx.filterMap fun ((parameters, list), index) =>
      let largest := largestNumber parameters
      if list.length == largest then none
      else some { place := header,
                  message := s!"statement {index + 1} uses parameter numbers up to {largest}, and its list has {list.length} values; give one value for each number from 1 to {largest}, with NULL for a number that no parameter uses" }

open Lean Elab Term Belay.Sqlite

/-- Run an evaluation. An error is logged where Lean raised it and the result is absent, so that
one wrong input does not hide the others. -/
def attempt {α : Type} (action : TermElabM (Option α)) : TermElabM (Option α) := do
  try action catch error => do logException error; return none

open Lean Elab Term Belay.Sqlite

/-- The evaluated closed inputs of a block. -/
structure Inputs where
  /-- The database that every run of the block starts from. -/
  database : Database
  /-- The clock and counters of the run; {name}`Env.default` when the header gives none. -/
  environment : Env
  /-- The complete typed observation from {lit}`(expected := name)`, if the header gives one. -/
  typedOutputs : Option (List Output)
  /-- The values of each statement from {lit}`(values := name)`, if the header gives them. -/
  explicitValues : Option (List (List Belay.Sqlite.Model.Value))

end Belay.Sqlite.SqlDoc

/-! The closed inputs of a checked SQL documentation block: the database it starts from, the
environment, and the optional typed observation and explicit parameter values. Each is a
definition that the file or an import supplies, evaluated while the file elaborates. -/

namespace Belay.Sqlite.SqlDoc

open Lean Elab Term Belay.Sqlite

/-- A database exists, which the evaluation of a closed database needs. -/
local instance : Nonempty Database := ⟨Database.empty⟩

/-- An environment exists, which the evaluation of a closed environment needs. -/
local instance : Nonempty Env := ⟨Env.default⟩

/-- Evaluate the closed definition that an option names, or absent when the option is not
given or its evaluation failed. -/
def evaluateOption {α : Type} [Nonempty α] (option what : String) (type : Expr) (argument : Option Argument) :
    TermElabM (Option (Option α)) := do
  let some argument := argument | return some none
  let result ← attempt do
    let name ← definitionName option argument.value
    closedValue α what type name
  return result.map some

/-- Evaluate the inputs named by the header. The missing database is an error at the block, and
the other problems are errors at their arguments. The result is absent when any input is not
available, and no error follows from an input that Lean already rejects. -/
def evaluateInputs (source : BlockSource) (header : Header) : TermElabM (Option Inputs) := do
  if header.database.isNone then
    source.reportBlock "a SQL block needs the database it starts from; add (db := name) to the header, with the name of a closed Database definition, or (db := Database.empty) for a database without tables"
  let database ← evaluateOption "db" "database" (mkConst ``Database) header.database
  let environment ← evaluateOption "env" "environment" (mkConst ``Env) header.environment
  let typed ← evaluateOption "expected" "expected outputs" outputsType header.typedOutputs
  let explicit ← evaluateOption "values" "parameter values" valueListsType header.explicitValues
  match database, environment, typed, explicit with
  | some (some database), some environment, some typedOutputs, some explicitValues =>
    return some { database, environment := environment.getD Env.default, typedOutputs, explicitValues }
  | _, _, _, _ => return none

end Belay.Sqlite.SqlDoc
