module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices

public section

set_option doc.verso true

/-! The rows of a compound {lit}`SELECT` (ADR 0019, D3): the duplicate rule, which
{lit}`SELECT DISTINCT` shares, and each operator over the rows of its left operand and of its
right term. SQLite compares the rows of a compound without affinity, under the collation of each
compound column, and NULL equals NULL. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether two result rows compare equal under the collation of each column, as
{lit}`SELECT DISTINCT` and a compound {lit}`SELECT` compare them; NULL equals NULL. -/
def sameOutput (collations : List Collation) (first second : List Value) : Bool :=
  first.length == second.length && (collations.zip (first.zip second)).all fun (collation, a, b) =>
    collation.compare a b == .eq

/-- Whether every two rows that compare equal ({name}`sameOutput`) are the same values, so that
the row that SQLite keeps of a set of equal rows does not depend on its plan. -/
def equalRowsIdentical (collations : List Collation) (rows : List (List Value)) : Bool :=
  rows.all fun first => rows.all fun second => !sameOutput collations first second || first == second

/-- The first row of each set of equal rows ({name}`sameOutput`), in order. -/
def distinctRows (collations : List Collation) (rows : List (List Value)) : List (List Value) :=
  rows.foldl (fun kept row => if kept.any (sameOutput collations · row) then kept else kept ++ [row]) []

/-- The rows of an operator over the rows of its left operand and of its right term
({name}`CompoundOperator`): {lit}`UNION ALL` gives both lists; {lit}`UNION` the distinct rows of
both ({name}`distinctRows`); {lit}`INTERSECT` the distinct left rows that equal a right row; and
{lit}`EXCEPT` the distinct left rows that equal no right row. Supply an arrangement to choose
the first member of each class, or use the default for input order. -/
def _root_.Belay.Sqlite.Model.CompoundOperator.combine (collations : List Collation)
    (op : CompoundOperator) (left right : List (List Value))
    (choice : OperatorChoice op := OperatorChoice.sample op) : List (List Value) :=
  match op, choice with
  | .unionAll, _ => left ++ right
  | .union, rows => distinctRows collations (rows.getD (left ++ right))
  | .intersect, rows =>
    (distinctRows collations (rows.getD left)).filter fun row =>
      right.any (sameOutput collations row)
  | .except, rows =>
    (distinctRows collations (rows.getD left)).filter fun row =>
      !right.any (sameOutput collations row)

/-- Whether the rows that an operator keeps are the same values in every plan of SQLite: always
for {lit}`UNION ALL`; for {lit}`UNION` when the equal rows of both sides are identical
({name}`equalRowsIdentical`); for {lit}`INTERSECT` and {lit}`EXCEPT`, which keep left rows
only, when the equal left rows are identical. -/
def _root_.Belay.Sqlite.Model.CompoundOperator.keepsCertain (collations : List Collation) :
    CompoundOperator → List (List Value) → List (List Value) → Bool
  | .unionAll, _, _ => true
  | .union, left, right => equalRowsIdentical collations (left ++ right)
  | .intersect, left, _ | .except, left, _ => equalRowsIdentical collations left

/-- Fold the written terms with one choice per operator occurrence. The accumulator can also
hold the unconsumed child runs when two occurrences read different rows at the same index. -/
def CompoundChoices.foldl {α β : Type} (step : α → (op : CompoundOperator) → β →
    OperatorChoice op → α) : (terms : List (CompoundOperator × β)) →
    CompoundChoices (compoundOperators terms) → α → α
  | [], _, acc => acc
  | (op, i) :: rest, choices, acc => foldl step rest choices.2 (step acc op i choices.1)

/-- Combine the supplied operand lists in written order. Accumulate the conjunction of a test
on the actual inputs of each step. For example, test representative certainty or choice validity.
The reader can take a resolved index or a particular occurrence's selected rows. -/
def combinedRows {β : Type} (cols : List Collation) (read : β → List (List Value))
    (test : (op : CompoundOperator) → List (List Value) → List (List Value) →
      OperatorChoice op → Bool)
    (terms : List (CompoundOperator × β)) (choices : CompoundChoices (compoundOperators terms))
    (acc : List (List Value) × Bool) : List (List Value) × Bool :=
  CompoundChoices.foldl (fun (rows, ok) op term choice =>
    let right := read term
    (op.combine cols rows right choice, ok && test op rows right choice)) terms choices acc

/-- The rows of the terms of a compound for an outer row, combined from left to right
({name}`CompoundOperator.combine`), and whether every operator keeps certain rows
({name}`CompoundOperator.keepsCertain`). Each term is subquery {lit}`index` of the context
({name}`EvalContext.subqueries`). Use the default choices for input order. -/
def Compound.combined (context : EvalContext) (compound : Compound) (outer : List Value)
    (choices : CompoundChoices (compoundOperators compound.rest) :=
      CompoundChoices.sample (compoundOperators compound.rest)) : List (List Value) × Bool :=
  combinedRows compound.collations (fun index => (context.subqueries index outer).rows)
    (fun op left right _ => op.keepsCertain compound.collations left right)
    compound.rest choices ((context.subqueries compound.first outer).rows, true)

/-- The result rows of a compound for an outer row, before its {lit}`ORDER BY` and its window
({name}`Compound.combined`). -/
def Compound.rows (context : EvalContext) (compound : Compound) (outer : List Value) : List (List Value) :=
  (compound.combined context outer).1

end Belay.Sqlite.Model.Resolved
