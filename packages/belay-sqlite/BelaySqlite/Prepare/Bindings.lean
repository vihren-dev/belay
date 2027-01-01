module

public import BelaySqliteDomain.Exec

public section

set_option doc.verso true

/-! Binding slots belong to written syntax. A repeated parameter keeps its number and
even an unused common table expression contributes slots. Resolution can discard both. -/

namespace BelaySqlite
open Belay.Sqlite.Model

section
open Belay.Sqlite.Model.Syntax

/-- Combine disjoint parts of the syntax. A malformed slot invalidates the whole shape. -/
private def combine : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

/-- Fold the parts of a clause without allocating a dense slot array. -/
private def widths {α : Type} (width : α → Option Nat) (items : List α) : Option Nat :=
  items.foldl (fun w item => combine w (width item)) (some 0)

mutual
/-- Scan written operands. A subquery index refers to a separate entry in the statement. -/
private def exprWidth : Expr → Option Nat
  | .parameter 0 => none
  | .parameter n => some n
  | .compare _ x y | .and x y | .or x y | .arithmetic _ x y | .concatenate x y =>
    combine (exprWidth x) (exprWidth y)
  | .not x | .isNull x _ | .negate x | .positive x | .cast x _ | .collate x _
  | .inQuery x .. | .raise _ (some x) => exprWidth x
  | .call _ xs | .caseOf xs _ => exprWidths xs
  | .inList x xs _ => combine (exprWidth x) (exprWidths xs)
  | .between x y z _ => combine (exprWidth x) (combine (exprWidth y) (exprWidth z))
  | .null | .numeric _ | .string _ | .blob _ | .currentTime _ | .identifier .. | .qualified ..
  | .callStar _ | .raise _ none | .exists _ | .subquery _ => some 0

/-- Scan an argument list, including every arm of a conditional. -/
private def exprWidths : List Expr → Option Nat
  | [] => some 0
  | x :: xs => combine (exprWidth x) (exprWidths xs)
end

/-- Inspect the projections of a query or a RETURNING clause. -/
private def resultWidth : ResultColumn → Option Nat
  | .expression x .. => exprWidth x
  | .star | .sourceStar _ => some 0

/-- Table-valued functions can refer to statement parameters. -/
private def sourceWidth (source : TableReference) : Option Nat :=
  exprWidths (source.arguments.getD [])

/-- Scan all clauses of one query block. Compound terms have separate subquery entries. -/
private def queryWidth (q : Subquery) : Option Nat :=
  widths id [widths resultWidth q.columns, widths sourceWidth q.source.toList,
    widths (fun j => combine (sourceWidth j.source) (widths exprWidth j.condition.toList)) q.joins,
    exprWidths q.groupBy, widths (fun t => exprWidth t.expression) q.orderBy,
    exprWidths [q.filter, q.having, q.limit, q.offset].reduceOption]

/-- Scan SET assignments and the condition of an UPDATE. -/
private def updateWidth (assignments : List (Identifier × Expr)) (filter : Option Expr) : Option Nat :=
  combine (widths (fun a => exprWidth a.2) assignments) (widths exprWidth filter.toList)

/-- An UPSERT can use parameters in its update clause. -/
private def conflictWidth (clause : ConflictClause) : Option Nat :=
  match clause.action with
  | .nothing => some 0
  | .update assignments filter => updateWidth assignments filter

/-- Scan the statement forms shared by ordinary statements and trigger bodies. -/
private def bodyWidth : BodyStatement → Option Nat
  | .insert _ _ rows conflicts _ subs =>
    widths id [widths exprWidths rows, widths conflictWidth conflicts, widths queryWidth subs]
  | .update _ assignments filter subs => combine (updateWidth assignments filter) (widths queryWidth subs)
  | .delete _ filter subs => combine (widths exprWidth filter.toList) (widths queryWidth subs)
  | .select columns source joins filter groupBy orderBy limit offset subs having _ =>
    let q : Subquery := { columns, source, joins, filter, groupBy, orderBy, limit, offset, having, parent := none }
    combine (queryWidth q) (widths queryWidth subs)

/-- Collect expression slots even when the resolver can reject the column definition. -/
private def columnWidth (column : ColumnDefinition) : Option Nat :=
  widths (fun constraint => match constraint with
    | .default x _ | .check x .. | .generated x _ => exprWidth x
    | .notNull .. | .primaryKey .. | .unique .. | .collate .. | .references .. | .deferral .. =>
      some 0) column.constraints

/-- The largest written parameter number in a statement, including its indexed subqueries.
For example, two uses of {lit}`?3` require three slots. A statement without parameters
gives {lean}`some 0`. Slot zero in hand-written syntax gives {lean}`(none : Option Nat)`.
Use the original statement before the resolver removes unused clauses. -/
def parameterWidth : Statement → Option Nat
  | .select cols src joins cond groups orders lim off subs having distinct _ =>
    bodyWidth (.select cols src joins cond groups orders lim off subs having distinct)
  | .insert table cols rows conflicts alg returning subs _ =>
    combine (bodyWidth (.insert table cols rows conflicts alg subs)) (widths resultWidth returning)
  | .insertSelect _ _ src conflicts _ returning _ =>
    widths id [queryWidth src.query, widths queryWidth src.subqueries,
      widths conflictWidth conflicts, widths resultWidth returning]
  | .update table assignments filter returning subs .. =>
    combine (bodyWidth (.update table assignments filter subs)) (widths resultWidth returning)
  | .delete table filter returning subs .. =>
    combine (bodyWidth (.delete table filter subs)) (widths resultWidth returning)
  | .createView _ _ _ q subs .. => combine (queryWidth q) (widths queryWidth subs)
  | .createIndex _ _ _ terms filter .. =>
    combine (widths (fun t => exprWidth t.expression) terms) (widths exprWidth filter.toList)
  | .createTrigger _ _ _ _ _ cond body .. =>
    combine (widths exprWidth cond.toList) (widths bodyWidth body)
  | .createTable _ columns constraints .. =>
    combine (widths columnWidth columns) (widths (fun c => match c with
      | .check x .. => exprWidth x
      | .primaryKey .. | .unique .. | .foreignKey .. | .deferral .. => some 0) constraints)
  | .addColumn _ column _ => columnWidth column
  | .begin .. | .commit | .rollback | .pragma .. | .renameTable .. | .renameColumn ..
  | .dropColumn .. | .dropTable .. | .dropView .. | .dropIndex .. | .dropTrigger .. => some 0
end

/-- A restriction of the prepared binding interface. For example, an extra value
gives a surplus even if the statement would ignore that value. -/
inductive BindingError where
  /-- A slot is zero or exceeds the active profile's parameter limit. -/
  | invalidSlot
  /-- More values were supplied than the statement has slots. -/
  | surplus
  /-- An integer, text or blob exceeds the storage bounds of this profile. -/
  | unsupportedValue
  deriving Repr, DecidableEq

/-- Whether a supplied cell fits the runtime representation. All REAL bit patterns
are accepted because {name}`boundValue` converts NaN to NULL on read. Use
{lean}`Value.null` for a gap before a later slot. -/
def bindingSupported (limits : Limits) : Value → Bool
  | .null | .real _ => true
  | .integer i => fitsInt64Range i
  | .text bytes | .blob bytes => decide (bytes.length ≤ limits.length)

/-- Validate the current values against {name}`parameterWidth` and the active profile.
Pass the values through unchanged for {name}`parameterValue`. Omit trailing slots to
read NULL. For example, {lit}`?3` accepts zero to three values. This checked interface
refuses surplus values that the raw evaluator would ignore. -/
def checkBindings (profile : Profile) (width : Option Nat) (values : List Value) :
    Except BindingError (List Value) :=
  match width with
  | none => .error .invalidSlot
  | some n =>
    if n > profile.limits.variableNumber then .error .invalidSlot
    else if values.length > n then .error .surplus
    else if values.all (bindingSupported profile.limits) then .ok values
    else .error .unsupportedValue

end BelaySqlite
