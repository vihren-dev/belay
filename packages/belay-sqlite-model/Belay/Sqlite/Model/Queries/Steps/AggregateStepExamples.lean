import Belay.Sqlite.Model.Queries.Steps.CallStepTests

set_option doc.verso true

/-!
# Examples of the aggregate steps

The kernel checks four cases. {lit}`group_concat` over two rows permits both orders of the text,
and its certainty test is false. {lit}`min` under {lit}`NOCASE` over {lit}`'a'` and {lit}`'A'`
permits each of the two values, which compare equal and differ, and its certainty test is false.
A member is not a valid choice of {lit}`count(*)`. {lit}`count(x)` is certain: its meaning
permits only the value of the evaluator.
-/

namespace Belay.Sqlite.Model.AggregateStepExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The context of the examples. -/
def context : EvalContext := .plain 0

/-- The value {lit}`'a'`. -/
def lowerA : Value := .text [97]

/-- The value {lit}`'A'`. -/
def upperA : Value := .text [65]

/-- The value {lit}`'b'`. -/
def lowerB : Value := .text [98]

/-- Two rows of one cell: {lit}`'a'` and {lit}`'b'`. -/
def twoTexts : List (List Value) := [[lowerA], [lowerB]]

/-- Two rows of one cell: {lit}`'a'` and {lit}`'A'`. -/
def twoCases : List (List Value) := [[lowerA], [upperA]]

/-- {lit}`group_concat(x)` of the first cell. -/
def concat : Aggregate := .groupConcat (.column 0) none

/-- {lit}`min(x COLLATE NOCASE)` of the first cell. -/
def minNocase : Aggregate := .min (.column 0) .nocase

/-- {lit}`group_concat` permits {lit}`'a,b'`, the sample. -/
example : (callStep context concat).meaning (Bag.ofList twoTexts) (.text [97, 44, 98]) :=
  ((callStep_lawful context concat).meaning_iff twoTexts _).mpr
    ⟨{}, by decide +kernel, by decide +kernel⟩

/-- {lit}`group_concat` also permits {lit}`'b,a'`, with the arrangement of the rows in the other
order. -/
example : (callStep context concat).meaning (Bag.ofList twoTexts) (.text [98, 44, 97]) :=
  ((callStep_lawful context concat).meaning_iff twoTexts _).mpr
    ⟨{ rows := some [[lowerB], [lowerA]] }, by decide +kernel, by decide +kernel⟩

/-- The certainty test of {lit}`group_concat` is false on the two rows. -/
example : (callTest context concat).test twoTexts = false := by decide +kernel

/-- {lit}`min` under {lit}`NOCASE` permits {lit}`'a'`, the sample: the first least value. -/
example : (callStep context minNocase).meaning (Bag.ofList twoCases) lowerA ∧
    minNocase.eval context twoCases = lowerA :=
  ⟨((callStep_lawful context minNocase).meaning_iff twoCases _).mpr
    ⟨{}, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- {lit}`min` under {lit}`NOCASE` also permits {lit}`'A'`, which compares equal to {lit}`'a'`,
with the member as the choice. -/
example : (callStep context minNocase).meaning (Bag.ofList twoCases) upperA :=
  ((callStep_lawful context minNocase).meaning_iff twoCases _).mpr
    ⟨{ member := some upperA }, by decide +kernel, by decide +kernel⟩

/-- {lit}`'b'` is not a valid member: it is not a least value. -/
example : (callStep context minNocase).valid twoTexts { member := some lowerB } = false := by
  decide +kernel

/-- A member is not a valid choice of {lit}`count(*)`: only {lit}`min` and {lit}`max` have an
extremum class. -/
example : (callStep context .countRows).valid twoTexts { member := some (.integer 2) } = false := by
  decide +kernel

/-- The certainty test of {lit}`min` under {lit}`NOCASE` is false on {lit}`'a'` and {lit}`'A'`,
and true on {lit}`'a'` and {lit}`'b'`. -/
example : (callTest context minNocase).test twoCases = false ∧
    (callTest context minNocase).test twoTexts = true := by decide +kernel

/-- {lit}`count(x)` is certain: its meaning on the two rows permits only the value 2. -/
example : (callStep context (.count (.column 0))).meaning (Bag.ofList twoTexts) =
    pure (.integer 2) := by
  rw [callStep_meaning_of_test context _ (callTest_count context (.column 0) twoTexts).1]
  exact congrArg pure (by decide +kernel)

end Belay.Sqlite.Model.AggregateStepExamples
