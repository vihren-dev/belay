module

import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The window of a query whose {lit}`LIMIT` or {lit}`OFFSET` is a parameter (ADR 0019, slice 1):
when the query starts, SQLite reads the bound values with {lit}`OP_MustBeInt`, which fails the
statement with {lit}`datatype mismatch` for a value that is not an integer. -/

namespace Belay.Sqlite.Model

/-- The integer that SQLite's {lit}`OP_MustBeInt` reads from a {lit}`LIMIT` or {lit}`OFFSET`
value: the integer of the NUMERIC store of the value ({name}`numericStore`) when it is a 64-bit
integer; {lean}`(none : Option Int)`, a {lit}`datatype mismatch`, for every other value.
For example, the text {lit}`2` gives {lean}`some (2 : Int)` and NULL gives {lean}`(none : Option Int)`. -/
def windowInteger (value : Value) : Option Int :=
  match numericStore value with
  | .integer whole => if fitsInt64Range whole then some whole else none
  | .null | .real _ | .text _ | .blob _ => none

end Belay.Sqlite.Model

namespace Belay.Sqlite.Model.Resolved

/-- The {lit}`LIMIT` of a query with the statement's values: the literal {name}`Query.limit`
without a parameter; for {lit}`LIMIT ?`, the integer of its parameter ({name}`parameterValue`,
{name}`windowInteger`), where a negative integer is no limit. The outer
{lean}`(none : Option (Option Nat))` is a value without an integer. -/
def Query.boundLimit (parameters : List Value) (query : Query) : Option (Option Nat) :=
  match query.limitParameter with
  | none => some query.limit
  | some number => (windowInteger (parameterValue parameters number)).map fun value =>
    if value < 0 then none else some value.toNat

/-- The {lit}`OFFSET` of a query with the statement's values and its bound {lit}`limit`: the literal
{name}`Query.offset` without a parameter; for {lit}`OFFSET ?`, 0 when the {lit}`limit` is 0, because
SQLite then does not read the {lit}`OFFSET`, else the integer of its parameter, where a negative
integer skips no rows. {lean}`(none : Option Nat)` is a value without an integer. -/
def Query.boundOffset (parameters : List Value) (query : Query) (limit : Option Nat) : Option Nat :=
  match query.offsetParameter with
  | none => some query.offset
  | some number =>
    if limit == some 0 then some 0 else (windowInteger (parameterValue parameters number)).map Int.toNat

/-- The query with its window bound to the statement's values, in SQLite's order: SQLite reads the
{lit}`LIMIT` first ({name}`Query.boundLimit`), and the {lit}`OFFSET` only when the {lit}`LIMIT` is
not 0 ({name}`Query.boundOffset`). {lean}`(none : Option Query)` is a {lit}`datatype mismatch`:
a value that SQLite reads is not an integer. The result has no window parameters
({name}`Query.limitParameter` and {name}`Query.offsetParameter` are none), so the readers of
{name}`Query.limit` and {name}`Query.offset` use the bound window. A query without window
parameters is the same query. -/
def Query.bindWindow (parameters : List Value) (query : Query) : Option Query :=
  (query.boundLimit parameters).bind fun limit => (query.boundOffset parameters limit).map fun offset =>
    { query with limit, offset, limitParameter := none, offsetParameter := none }

end Belay.Sqlite.Model.Resolved
