module

public import BelaySqliteDomain.Forms.Syntax

@[expose] public section

set_option doc.verso true

/-! A host program sends statements one at a time and uses each concrete
reply to choose the next statement. Both SQLite evaluators use this syntax. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- An observation available to the next statement of a program. For
example, {lean}`Reply.done 0` is a completion with no changed rows. -/
inductive Reply where
  /-- All rows read in this execution, in the order received. -/
  | rows (values : List (List Value))
  /-- A completion carrying the number of changed rows. -/
  | done (changes : Nat)
  /-- A failure carrying the primary SQLite result code. -/
  | error (code : Nat)
  deriving DecidableEq

/-- A program that sends statements to a database and gives a value of type
{lit}`α`. For example, {lean}`(Sql.pure 1 : Sql Nat)` sends no statement
and gives 1. The continuation of a statement is a function. To compare the
results of two programs, compare the values their runs give. -/
inductive Sql (α : Type) where
  /-- The program that sends no statement and gives the value. -/
  | pure (value : α)
  /-- Send a statement with its bound parameters. Use {lit}`rest` to choose
  the remaining program from the reply. A gap ends the run before {lit}`rest`
  is called. -/
  | exec (statement : Syntax.Statement) (values : List Value) (rest : Reply → Sql α)

namespace Sql

/-- Run the program and then the program that {lit}`next` gives for its
value. For example, {lean}`(Sql.pure 1).bind Sql.pure` gives 1. -/
def bind {α β : Type} : Sql α → (α → Sql β) → Sql β
  | .pure value, next => next value
  | .exec statement values rest, next => .exec statement values fun output => (rest output).bind next

/-- Apply a function to the program's value and keep its statement sequence.
For example, {lean}`(Sql.pure 1).map Nat.succ` gives 2. -/
def map {α β : Type} (function : α → β) : Sql α → Sql β
  | .pure value => .pure (function value)
  | .exec statement values rest => .exec statement values fun output => (rest output).map function

/-- Use {lit}`do` notation to write programs. Its {lit}`pure` is
{name}`Sql.pure`, its {lit}`>>=` is {name}`Sql.bind`, and its {lit}`<$>`
is {name}`Sql.map`. -/
instance : Monad Sql where
  pure := Sql.pure
  bind := Sql.bind
  map := Sql.map

end Sql

/-- Send statements with their bound values in list order and give their
replies in the same order. For example, {lean}`sendStatements []` gives an
empty list. -/
def sendStatements : List (Syntax.Statement × List Value) → Sql (List Reply)
  | [] => .pure []
  | (statement, values) :: rest => .exec statement values fun output => (sendStatements rest).map (output :: ·)

end Belay.Sqlite
