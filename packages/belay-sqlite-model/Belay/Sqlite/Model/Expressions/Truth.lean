module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Expressions.Comparison

import all Belay.Sqlite.Model.Expressions.ExprFault

public section

set_option doc.verso true

/-! The truth of a value as a condition, and SQLite's {lit}`AND`, {lit}`OR` and {lit}`NOT` on
values. The evaluation of expressions ({lit}`ExprEval.lean`) computes the three operators with
{lit}`Value.and`, {lit}`Value.or` and {lit}`Value.not`. -/

namespace Belay.Sqlite.Model

/-- SQL's three truth values. A {lit}`WHERE` keeps a row only for {lean}`Truth.true`. -/
inductive Truth where
  /-- True. -/
  | true
  /-- False. -/
  | false
  /-- Unknown: the condition is NULL. -/
  | unknown
  deriving Repr, DecidableEq

/-- The truth of a value as a condition: {lean}`Truth.unknown` for NULL, {lean}`Truth.true` for
a value that SQLite reads as true ({name}`Resolved.truthy`), and {lean}`Truth.false` for every
other value. For example, {assert}`(Value.integer 2).truth = .true`. -/
def Value.truth (value : Value) : Truth :=
  if value.isNull then .unknown else if Resolved.truthy value then .true else .false

/-- Three-valued AND: false when one side is false, else unknown when one side is unknown. -/
def Truth.and : Truth → Truth → Truth
  | .false, .false | .false, .true | .false, .unknown | .true, .false | .unknown, .false => .false
  | .unknown, .unknown | .unknown, .true | .true, .unknown => .unknown
  | .true, .true => .true

/-- Three-valued OR: true when one side is true, else unknown when one side is unknown. -/
def Truth.or : Truth → Truth → Truth
  | .true, .true | .true, .false | .true, .unknown | .false, .true | .unknown, .true => .true
  | .unknown, .unknown | .unknown, .false | .false, .unknown => .unknown
  | .false, .false => .false

/-- Three-valued NOT: unknown stays unknown. -/
def Truth.not : Truth → Truth
  | .true => .false
  | .false => .true
  | .unknown => .unknown

/-- SQLite's {lit}`a AND b`: 0 when one side is false, else NULL when one side is NULL, else 1. -/
def Value.and (a b : Value) : Value :=
  if Resolved.falsy a || Resolved.falsy b then Model.truth false else if a.isNull || b.isNull then .null else Model.truth true

/-- SQLite's {lit}`a OR b`: 1 when one side is true, else NULL when one side is NULL, else 0. -/
def Value.or (a b : Value) : Value :=
  if Resolved.truthy a || Resolved.truthy b then Model.truth true else if a.isNull || b.isNull then .null else Model.truth false

/-- SQLite's {lit}`NOT a`: NULL for NULL, else 1 when the value is not true, else 0. -/
def Value.not (value : Value) : Value :=
  if value.isNull then .null else Model.truth (!Resolved.truthy value)

end Belay.Sqlite.Model
