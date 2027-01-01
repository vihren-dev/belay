module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Context
public import BelaySqliteDomain.Resolution.Scope.Errors
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Write.TriggerProgram
public import BelaySqliteDomain.Values.Exec -- shake: keep
import BelaySqliteDomain.Resolution.Ddl.Drops
import BelaySqliteDomain.Resolution.Select.QueryBody
import BelaySqliteDomain.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! Trigger preparation can retain a failed attempt and its name trace. -/

namespace Belay.Sqlite.Model

/-- A computation that may fail, run so that its failure is a value: the outcome is the
computation's {lit}`Except` and the trace stays, also after a failure. -/
def Traced.attempt {ε ε' α : Type} (computation : Traced ε α) : Traced ε' (Except ε α) :=
  ⟨.ok computation.drop, computation.trace, computation.log⟩

/-! A raising SELECT must have a single unambiguous evaluation order. -/

/-- Whether a query of a raising SELECT is one that the model evaluates: no source, no
aggregate, no grouping, order, window, {lit}`HAVING` or {lit}`DISTINCT`, no subquery and no call
that can fail, so its one row raises in a known order. -/
def raiseQueryPlain (query : Resolved.Query) (subqueries : List Resolved.Query) : Bool :=
  query.sources.isEmpty && !query.aggregate && query.groupBy.isEmpty && query.orderBy.isEmpty && query.limit.isNone &&
    query.offset == 0 && query.having.isNone && query.distinct.isNone && subqueries.isEmpty &&
    !query.expressions.any (·.any Resolved.Expr.isFallibleCall)

/-! Name resolution of CREATE TRIGGER and DROP TRIGGER (ADR 0018, D5), with the prepare errors
in the order of SQLite's {lit}`sqlite3BeginTrigger` and {lit}`sqlite3DropTrigger`. The catalog
keeps a trigger as written; the writes that may run it resolve its statements. -/

/-- Resolve CREATE TRIGGER of the name on the table: a table that does not exist is
{lit}`no such table: main.%s`; a name that begins with {lit}`sqlite_` is
{lit}`object name reserved for internal use`; the name of a trigger of the catalog is
{lit}`trigger %T already exists`, and with {lit}`IF NOT EXISTS` a statement that does nothing;
a table whose name begins with {lit}`sqlite_`, SQLite's schema tables too, is
{lit}`cannot create trigger on system table`; a parameter in the condition or the body is
{lit}`trigger cannot use variables` ({name}`ExprError.triggerVariables`). Otherwise the trigger
joins the end of the catalog. A trigger on a view, after the checks of its name, is
{name}`PrepareError.viewTrigger`: a view takes only INSTEAD OF triggers, which the model does not hold. -/
def resolveCreateTrigger (catalog : Catalog) (name : Identifier) (ifNotExists : Bool) (trigger : CatalogTrigger)
    (target : Catalog := catalog) : StatementResolution :=
  let source := if trigger.temporary then target else catalog
  match source.findTable trigger.table, schemaTableName? trigger.table with
  | none, none =>
    if (source.findView trigger.table).isSome then
      if reservedName name then prepareError catalog (.expression (.reservedName name))
      else if (catalog.findTrigger name).isSome then
        if ifNotExists then .ok (.drop [], catalog.drop []) else prepareError catalog (.triggerExists name)
      else prepareError catalog (.viewTrigger (trigger.time == .before) trigger.table)
    else prepareError catalog (.noSuchReferencedTable trigger.table)
  | some _, _ | none, some _ =>
    if reservedName name then prepareError catalog (.expression (.reservedName name))
    else if (catalog.findTrigger name).isSome then
      if ifNotExists then .ok (.drop [], catalog.drop []) else prepareError catalog (.triggerExists name)
    else if reservedName trigger.table then prepareError catalog (.expression .triggerOnSystemTable)
    else if Syntax.Expr.optionParameter trigger.condition || trigger.body.any Syntax.BodyStatement.hasParameter then
      prepareError catalog (.expression .triggerVariables)
    else .ok (.createTrigger catalog.length name trigger, catalog.createTrigger name trigger)

/-- Resolve DROP TRIGGER: the trigger with the name leaves the catalog ({name}`Catalog.drop`); a
name that no trigger has is {lit}`no such trigger: %S`, and with {lit}`IF EXISTS` a DROP of
nothing. -/
def resolveDropTrigger (catalog : Catalog) (name : Identifier) (ifExists : Bool) : StatementResolution :=
  match catalog.findTrigger name with
  | some (position, _) => .ok (.drop [position], catalog.drop [position])
  | none => if ifExists then .ok (.drop [], catalog.drop []) else prepareError catalog (.noSuchTrigger name)

/-! Trigger resolution recognizes RAISE calls and their error messages. -/

/-- The kind of a {lit}`RAISE` expression; none for another expression. -/
def Syntax.Expr.raiseKind? : Syntax.Expr → Option Syntax.RaiseKind
  | .raise kind _ => some kind
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .negate _
  | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
  | .concatenate .. => none

/-- The message of a {lit}`RAISE` expression; none for {lit}`RAISE(IGNORE)` and for another
expression. -/
def Syntax.Expr.raiseMessage? : Syntax.Expr → Option Syntax.Expr
  | .raise _ message => message
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .negate _
  | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
  | .concatenate .. => none

/-- The positions of the results among the operands of a {lit}`CASE` after its base: each odd
position, and the last one of an odd number of operands, the {lit}`ELSE` result. -/
def caseResult (count index : Nat) : Bool := index % 2 == 1 || (count % 2 == 1 && index + 1 == count)

/-- How the result column of a SELECT raises: the column with each {lit}`RAISE` result as NULL,
the kind of each operand of its {lit}`CASE` after the base (none for an operand that does not
raise), and the messages of the {lit}`RAISE` results; none for a column that does not raise
there. -/
def raisingColumn : Syntax.Expr → Option (Syntax.Expr × List (Option Syntax.RaiseKind) × List Syntax.Expr)
  | written@(.raise kind _) => some (.null, [some kind], written.raiseMessage?.toList)
  | .caseOf operands hasBase =>
    let base := if hasBase then operands.take 1 else []
    let rest := if hasBase then operands.drop 1 else operands
    let kinds := rest.zipIdx.map fun (operand, index) => if caseResult rest.length index then operand.raiseKind? else none
    if kinds.all (·.isNone) then none
    else some (.caseOf (base ++ rest.zipIdx.map fun (operand, index) =>
        if caseResult rest.length index && operand.raiseKind?.isSome then .null else operand) hasBase,
      kinds, rest.filterMap fun operand => if operand.raiseKind?.isSome then operand.raiseMessage? else none)
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .negate _
  | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .concatenate .. => none

/-- The paths of the messages that {name}`raisingColumn` lists, in the same order, in the written
column: the message of a {lit}`RAISE` is its child 1, and the operand {lit}`j` of a {lit}`CASE` is
{lit}`[0, j]` (the base operand counts). -/
def raiseMessagePaths : Syntax.Expr → List (List Nat)
  | written@(.raise ..) => (written.raiseMessage?.map fun _ => [1]).toList
  | .caseOf operands hasBase =>
    let skip := if hasBase then 1 else 0
    ((operands.drop skip).zipIdx.filterMap fun (operand, index) =>
      if operand.raiseKind?.isSome && operand.raiseMessage?.isSome then some [0, skip + index, 1] else none)
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified .. | .negate _
  | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .concatenate .. => []

/-! The resolver records the location of errors in trigger statements. -/

/-- The outcome of a traced computation changed as a whole, with the trace kept. -/
def Traced.mapResult {ε ε' α β : Type} (change : Except ε α → Except ε' β) (computation : Traced ε α) :
    Traced ε' β :=
  ⟨change computation.drop, computation.trace, computation.log⟩

/-- The occurrence moved from the column that resolves a message to the place of the message in the written
column: {lit}`paths` are the places of the messages ({name}`raiseMessagePaths`). -/
def moveToMessage (paths : List (List Nat)) (occurrence : NameOccurrence) : NameOccurrence :=
  match occurrence.path with
  | 0 :: (column + 1) :: 0 :: rest => match paths[column]? with
    | some place => { occurrence with path := [0, 0, 0] ++ place ++ rest }
    | none => occurrence
  | _ => occurrence

/-! The {lit}`RAISE` that a trigger's SELECT may have (ADR 0018, D5): the one result column of a
SELECT without {lit}`FROM` is {lit}`RAISE(...)`, or a {lit}`CASE` some of whose results are
{lit}`RAISE(...)`. Resolution resolves the column with each such result as NULL, and reads the
arms of the {lit}`CASE` from the arguments of its {lit}`iif` ({lit}`resolveCase`): a condition,
then the result of the condition, and the {lit}`ELSE` result last. A {lit}`RAISE` anywhere else
stays in the expression, and its resolution is the restriction of a {lit}`RAISE` form. -/

/-- The arms of a raising {lit}`CASE` from the arguments of its {lit}`iif` and the kinds of the
operands: each condition with the kind of its result, and the kind of the {lit}`ELSE` result
last, none without {lit}`ELSE`. Lists of other lengths give no arm. -/
def raiseArms : List Resolved.Expr → List (Option Syntax.RaiseKind) →
    List (Resolved.Expr × Option Syntax.RaiseKind) × Option Syntax.RaiseKind
  | condition :: _ :: rest, _ :: kind :: kinds =>
    let (arms, otherwise) := raiseArms rest kinds
    ((condition, kind) :: arms, otherwise)
  | [_], [kind] => ([], kind)
  | [], _ | [_], [] | [_], _ :: _ :: _ | _ :: _ :: _, [] | _ :: _ :: _, [_] => ([], none)

end Belay.Sqlite.Model
