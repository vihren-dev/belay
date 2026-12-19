module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.QueryOperations

public section

set_option doc.verso true

/-! Assign representative choices to the operators that remove duplicate rows. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- The representative choice for one operator. UNION ALL takes unit. Each other operator takes
an optional arrangement of the rows it deduplicates. Use none for the input order. -/
@[expose] def OperatorChoice : CompoundOperator → Type
  | .unionAll => Unit
  | .union | .intersect | .except => Option (List (List Value))

/-- The input-order choice for every operator. -/
def OperatorChoice.sample : (op : CompoundOperator) → OperatorChoice op
  | .unionAll => ()
  | .union | .intersect | .except => none

/-- The operator spine of a compound, independent of the data attached to each term.
Structural recursion exposes the head operator when compiling dependent choices. -/
-- Lean must reduce the choice index when compiling CompoundChoices.foldl across modules.
@[expose] def compoundOperators {β : Type} : List (CompoundOperator × β) → List CompoundOperator
  | [] => []
  | (op, _) :: rest => op :: compoundOperators rest

/-- Choices in term order. Each position carries only the type of choice its operator reads. -/
@[expose] def CompoundChoices : List CompoundOperator → Type
  | [] => Unit
  | op :: rest => OperatorChoice op × CompoundChoices rest

/-- Select the input order at each compound operator. -/
def CompoundChoices.sample : (terms : List CompoundOperator) → CompoundChoices terms
  | [] => ()
  | op :: rest => (OperatorChoice.sample op, sample rest)

end Resolved

open Resolved

/-- Whether the supplied choice preserves the input to DISTINCT with all its multiplicities.
UNION reads both operands. INTERSECT and EXCEPT read the left. UNION ALL has no choice. -/
def CompoundOperator.validChoice (op : CompoundOperator) (left right : List (List Value))
    (choice : OperatorChoice op) : Bool :=
  match op, choice with
  | .unionAll, _ => true
  | .union, rows => rows.all fun l => decide (l.Perm (left ++ right))
  | .intersect, rows | .except, rows => rows.all fun l => decide (l.Perm left)

/-! The rows of a compound {lit}`SELECT` (ADR 0019, D3): the duplicate rule, which
{lit}`SELECT DISTINCT` shares, and each operator over the rows of its left operand and of its
right term. SQLite compares the rows of a compound without affinity, under the collation of each
compound column, and NULL equals NULL. -/

namespace Resolved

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

/-! How SQLite ends the run of a compound {lit}`SELECT` (ADR 0019, D3; {lit}`multiSelect` and
{lit}`multiSelectOrderBy` of {lit}`select.c`). Without {lit}`ORDER BY`, SQLite runs the terms
from left to right into temporary tables, skips the right term of {lit}`EXCEPT` and
{lit}`INTERSECT` when the left rows are empty, reads {lit}`LIMIT` and {lit}`OFFSET` at the point
that the last operator gives, and gives the rows of a {lit}`UNION ALL` after it directly, until
the {lit}`LIMIT` is full. The model makes a failure certain only where SQLite runs it in each
plan and gives no row before it. -/

/-- The window counters of a compound that gives its rows to the statement: the rows that
{lit}`OFFSET` still skips, the rows that {lit}`LIMIT` still allows (none for no limit), and the
number of rows given so far. -/
structure WindowCount where
  /-- The rows that {lit}`OFFSET` still skips. -/
  offset : Nat
  /-- The rows that {lit}`LIMIT` still allows, or none for no limit. -/
  limit : Option Nat
  /-- The rows given so far. -/
  given : Nat := 0

/-- The counters after a part of the compound gives {lit}`rows` rows: {lit}`OFFSET` skips first,
then {lit}`LIMIT` allows the rest up to its count. -/
def WindowCount.after (count : WindowCount) (rows : Nat) : WindowCount :=
  let skipped := min count.offset rows
  let given := match count.limit with
    | some limit => min limit (rows - skipped)
    | none => rows - skipped
  { offset := count.offset - skipped, limit := count.limit.map (· - given), given := count.given + given }

/-- The end of a term that SQLite runs into a temporary table: its own end, where a
{lit}`datatype mismatch`, which a term without a window does not have, is not described. -/
def RunEnd.intoTable : RunEnd → RunEnd
  | .done => .done
  | .may => .may
  | .function => .function
  | .overflow grouped => .overflow grouped
  | .mismatch => .may

/-- The end of a term that gives its rows directly to the statement, after the counters: a
certain failure stays certain only when no row came before it and no {lit}`OFFSET` skips the
term's row; an overflow of a query with {lit}`GROUP BY` may come after rows of its groups. -/
def RunEnd.direct (count : WindowCount) : RunEnd → RunEnd
  | .done => .done
  | .may => .may
  | .function => if count.given == 0 && count.offset == 0 then .function else .may
  | .overflow grouped => if count.given == 0 && !grouped then .overflow false else .may
  | .mismatch => .may

/-- The end of the terms of a {lit}`UNION ALL` chain that give their rows directly to the
statement, in order: SQLite does not run a term when the {lit}`LIMIT` is full, and stops at the
first term that does not end with {lean}`RunEnd.done`. -/
def directTerms (context : EvalContext) (outer : List Value) (count : WindowCount) : List Nat → RunEnd
  | [] => .done
  | index :: later =>
    if count.limit == some 0 then .done else
      let run := context.subqueries index outer
      match run.ending.direct count with
      | .done => directTerms context outer (count.after run.rows.length) later
      | .may => .may
      | .function => .function
      | .overflow grouped => .overflow grouped
      | .mismatch => .mismatch

/-- The representative choice for an operator and the index of its right operand.
Use the right-term index from {name}`Compound.rest`. -/
abbrev OperandChoices := Nat → (op : CompoundOperator) → OperatorChoice op

/-- The rows and the end of an operand that SQLite runs into a temporary table, from the rows
and the end of its left part and the steps after it, in order: each step runs its term
({name}`RunEnd.intoTable`) unless a term before it did not end with {lean}`RunEnd.done`, or the
operator is {lit}`EXCEPT` or {lit}`INTERSECT` and the left rows are empty.
Use the default choice to keep input order. -/
def fillSteps (context : EvalContext) (compound : Compound) (outer : List Value)
    (state : List (List Value) × RunEnd) (steps : List (CompoundOperator × Nat))
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    List (List Value) × RunEnd :=
  steps.foldl (fun (rows, ending) (operator, index) => match ending with
    | .done =>
      let run := context.subqueries index outer
      let skipped := match operator with
        | .except | .intersect => rows.isEmpty
        | .unionAll | .union => false
      if skipped then ([], .done) else
        (operator.combine compound.collations rows run.rows (choose index operator),
          run.ending.intoTable)
    | .may | .function | .overflow _ | .mismatch => (rows, ending)) state

/-- The end of a compound without {lit}`ORDER BY` whose last step before the {lit}`UNION ALL`
chain at its end has the operator and the right term {lit}`index`, after the steps before it in
reverse order: its left operand runs into a table ({name}`fillSteps`). For {lit}`UNION` and
{lit}`EXCEPT` the right term runs, and SQLite reads the window after it; for {lit}`INTERSECT`
SQLite reads the window first, and runs the right term only without {lit}`LIMIT 0`. SQLite skips
the right term of {lit}`EXCEPT` and {lit}`INTERSECT` when the left rows are empty. Then the
chain gives its rows ({name}`directTerms`). The window is none when a value of it is not an
integer. Each operator uses the choice for its right operand. -/
def stepEnd (context : EvalContext) (compound : Compound) (outer : List Value) (window : Option WindowCount)
    (operator : CompoundOperator) (index : Nat) (earlier : List (CompoundOperator × Nat)) (chain : List Nat)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    RunEnd :=
  let first := context.subqueries compound.first outer
  let (left, leftEnd) := fillSteps context compound outer (first.rows, first.ending.intoTable)
    earlier.reverse choose
  let right := context.subqueries index outer
  let rows := operator.combine compound.collations left right.rows (choose index operator)
  let rightEnd := match operator with
    | .except | .intersect => if left.isEmpty then .done else right.ending.intoTable
    | .unionAll | .union => right.ending.intoTable
  let readFirst := match operator with
    | .intersect => true
    | .unionAll | .union | .except => false
  match leftEnd, window with
  | .done, none => if readFirst || rightEnd == .done then .mismatch else rightEnd
  | .done, some count =>
    if readFirst && count.limit == some 0 then .done
    else if rightEnd != .done then rightEnd
    else directTerms context outer (count.after rows.length) chain
  | .may, _ => .may
  | .function, _ => .function
  | .overflow grouped, _ => .overflow grouped
  | .mismatch, _ => .mismatch

/-- The end of a compound without {lit}`ORDER BY`, over its steps in reverse order and the terms
of the {lit}`UNION ALL` chain at its end: with no step left, SQLite reads the window before the
first term, and the first term starts the chain; a {lit}`UNION ALL` step joins the chain; any
other step is the last before the chain ({name}`stepEnd`). Each step receives its operand choice. -/
def chainEnd (context : EvalContext) (compound : Compound) (outer : List Value) (window : Option WindowCount)
    (steps : List (CompoundOperator × Nat)) (chain : List Nat)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    RunEnd :=
  match steps with
  | [] => match window with
    | none => .mismatch
    | some count => directTerms context outer count (compound.first :: chain)
  | (.unionAll, index) :: earlier =>
    chainEnd context compound outer window earlier (index :: chain) choose
  | (.union, index) :: earlier =>
    stepEnd context compound outer window .union index earlier chain choose
  | (.except, index) :: earlier =>
    stepEnd context compound outer window .except index earlier chain choose
  | (.intersect, index) :: earlier =>
    stepEnd context compound outer window .intersect index earlier chain choose

/-- How SQLite ends the run of a compound query for an outer row (ADR 0019, D3). With
{lit}`ORDER BY`, SQLite reads the window before the first term, runs nothing for
{lit}`LIMIT 0`, and merges the sorted terms, so that a term that does not end with
{lean}`RunEnd.done` makes the end {lean}`RunEnd.may`. Without {lit}`ORDER BY`, the order of
{name}`chainEnd`. A window value that is not an integer is {lean}`RunEnd.mismatch` at the point
where SQLite reads it. Supply choices by right-term index, or use input order. -/
def Compound.ending (context : EvalContext) (query : Query) (compound : Compound) (outer : List Value)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    RunEnd :=
  let window := (query.bindWindow context.parameters).map fun bound => ({ offset := bound.offset, limit := bound.limit } : WindowCount)
  if query.orderBy.isEmpty then
    chainEnd context compound outer window compound.rest.reverse [] choose
  else match window with
    | none => .mismatch
    | some count =>
      if count.limit == some 0 || compound.terms.all fun index => (context.subqueries index outer).ending == RunEnd.done then .done else .may

end Resolved

end Belay.Sqlite.Model
