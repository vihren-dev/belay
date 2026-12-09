import Belay.Sqlite.Model.Queries.Steps.NestedCheckLaws

set_option doc.verso true

/-!
# Examples of the Level 1 check

The kernel evaluates the Level 1 check ({lit}`LinkedRoot.check`) of
{lit}`SELECT group_concat(c) FROM t` over a table {lit}`t` with the rows {lit}`'a'` and
{lit}`'b'`. SQLite can read the rows in each order, so the meaning permits {lit}`'a,b'` and
{lit}`'b,a'`.

- A certificate that arranges {lit}`'b'` first passes the check of {lit}`'b,a'`, so
  {lit}`'b,a'` is permitted ({name}`Belay.Sqlite.Model.Resolved.LinkedRoot.check_sound`).
- The check rejects the default certificate for {lit}`'b,a'`: the certificate is valid, but its
  result is {lit}`'a,b'`. This says nothing about {lit}`'b,a'`.
- The check rejects a certificate whose arrangement is not a permutation of the group.
-/

namespace Belay.Sqlite.Model.BlockCheckExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- The rows {lit}`'a'` and {lit}`'b'` of the table. -/
def lettersAB : List (List Value) := [[text "a"], [text "b"]]

/-- The database with the table {lit}`t(c TEXT)` and the rows of {name}`lettersAB`, with the rowids
1 and 2. -/
def letters : Database :=
  Database.ofTables [(Identifier.ofString "t",
    { shape := { columns := [{ name := Identifier.ofString "c", declaredType := some "TEXT" }] },
      rows := [{ rowid := 1, values := [text "a"] }, { rowid := 2, values := [text "b"] }] })]

/-- {lit}`SELECT group_concat(c) FROM t`. -/
def concat : Query :=
  { sources := [{ kind := .inner, source := .table 0, condition := none }], filter := none,
    aggregate := true, groupBy := [], columns := [.aggregate (.groupConcat (.column 0) none)],
    names := ["g"], orderBy := [], offset := 0, limit := none }

/-- The ranked result with the one row {lit}`'b,a'`. -/
def reversed : Ranked (List Value) := [Bag.ofList [[text "b,a"]]]

/-- The certificate that makes the {lit}`group_concat` column read {lit}`'b'` first. -/
def bFirst : BlockCertificate :=
  { groups := [(lettersAB, { columns := [(0, { rows := some [[text "b"], [text "a"]] })] })] }

/-- The concat query expands to one block with no subqueries. -/
def root : LinkedRoot concat := ⟨[], .nil, rfl, rfl⟩

/-- Apply the supplied group choices to the only block. -/
def witness (c : BlockCertificate) : root.tree.Cert :=
  ((c, CompoundChoices.sample _), (), ())

/-- The certificate {name}`bFirst` passes the Level 1 check of {name}`reversed`. -/
example : root.check context letters none (witness bFirst) reversed = true := by decide +kernel

/-- So the meaning of the query permits a result with the canonical form of {name}`reversed`. -/
theorem reversed_permitted : ∃ permitted, root.meaning context letters none permitted ∧
    permitted.canon = reversed.canon :=
  root.check_sound context letters none (witness bFirst) reversed (by decide +kernel)

/-- The default certificate is valid, but its result is {lit}`'a,b'`, so the check of
{name}`reversed` with it is false. -/
example : root.check context letters none (witness {}) reversed = false ∧
    root.check context letters none (witness {}) [Bag.ofList [[text "a,b"]]] = true := by decide +kernel

/-- An arrangement that is not a permutation of the group is not valid, so the check is false
also for the result that the arrangement shows. -/
example : root.check context letters none (witness
    { groups := [(lettersAB, { columns := [(0, { rows := some [[text "b"], [text "b"]] })] })] })
    [Bag.ofList [[text "b,b"]]] = false := by decide +kernel

end Belay.Sqlite.Model.BlockCheckExamples
