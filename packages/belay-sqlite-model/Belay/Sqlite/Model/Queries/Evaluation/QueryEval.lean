import Belay.Sqlite.Model.Queries.Evaluation.ExprEval
import Belay.Sqlite.Model.Queries.Evaluation.Summation
import Belay.Sqlite.Model.Shared.Execution.Comparison
import Belay.Sqlite.Model.Bags.Sample
import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificate

set_option doc.verso true

/-! The Expressions and Queries levels of ADR 0012, slice 1 and amendments 2 and 3: the
value of an expression over one row, and the result rows of a query over its source
rows ({lit}`QueryJoins.lean` joins the tables into the source rows; a joined row is the
concatenation of the cells of its tables). The steps follow the ADR in order: the
{lit}`WHERE` filter, the groups, the result columns, a stable sort by the
{lit}`ORDER BY` terms, and the {lit}`OFFSET` and {lit}`LIMIT` window. -/

namespace Belay.Sqlite.Model.Resolved

/-- The first value of a list that no later value improves on, ignoring NULL; NULL
when every value is NULL. A tie keeps the earlier value, as SQLite's {lit}`min()` and
{lit}`max()` do. -/
def extremum (better : Value → Value → Bool) (values : List Value) : Value :=
  (values.filter (!·.isNull)).foldl (fun best value => if best.isNull || better value best then value else best) .null

/-- The text of a value as {lit}`group_concat` appends it ({lit}`sqlite3_value_text`): the
decimal digits of an INTEGER, {name}`realText` of a REAL, and the bytes of TEXT and BLOB. -/
def concatText : Value → List UInt8
  | .null => []
  | .integer value => (toString value).toUTF8.toList
  | .real bits => realText (Float.ofBits bits)
  | .text bytes | .blob bytes => bytes

/-- The separator bytes of one row of {lit}`group_concat`: {lit}`,` without a separator argument,
none for a NULL one, else its text. -/
def concatSeparator : Option Value → List UInt8
  | none => [44]
  | some separator => concatText separator

/-- {lit}`group_concat` over the operand and separator values of a group's rows
({lit}`groupConcatStep`): NULL operands are skipped; the first other value starts the text,
and each later one adds the separator of its own row and then its text. -/
def concatRows : Option (List UInt8) → List (Value × Option Value) → Option (List UInt8)
  | text, [] => text
  | text, (value, separator) :: rest =>
    if value.isNull then concatRows text rest
    else concatRows (some (match text with
      | none => concatText value
      | some text => text ++ concatSeparator separator ++ concatText value)) rest

/-- For each text and list of rows: {name}`concatRows` gives the same text over the rows whose
operand is not NULL as over all rows, because it skips a NULL operand and its separator. Proof
sketch: induction on the rows; a NULL operand is skipped on both sides. -/
theorem concatRows_filter : ∀ (text : Option (List UInt8)) (rows : List (Value × Option Value)),
    concatRows text (rows.filter fun row => !row.1.isNull) = concatRows text rows
  | _, [] => rfl
  | text, (value, separator) :: rest => by
    cases null : value.isNull <;> simp [concatRows, null, concatRows_filter]

/-- The value of {lit}`group_concat` ({lit}`groupConcatFinalize`): the TEXT of {name}`concatRows`,
or NULL when every operand is NULL. -/
def groupConcatValue (rows : List (Value × Option Value)) : Value :=
  match concatRows none rows with
  | some text => .text text
  | none => .null

/-- The value of an aggregate over the rows of one group, read in the arrangement of the choice
({name}`CallChoice.arrange`); a {lit}`min` or {lit}`max` call gives the member of the choice
({name}`CallChoice.pick`). The JSON aggregates read whether each value has the JSON subtype
({name}`Expr.givesJson`). Without a choice, use the default {lean}`({} : CallChoice)`, which reads
the rows of the group in their order. -/
def Aggregate.eval (context : EvalContext) (rows : List (List Value)) (choice : CallChoice := {}) :
    Aggregate → Value
  | .countRows => .integer (choice.arrange rows).length
  | .count operand =>
    .integer ((choice.arrange rows).filter fun row => !(operand.eval context row).isNull).length
  | .min operand collation => choice.pick (extremum (fun a b => collation.compare a b == .lt)
    ((choice.arrange rows).map (operand.eval context)))
  | .max operand collation => choice.pick (extremum (fun a b => collation.compare a b == .gt)
    ((choice.arrange rows).map (operand.eval context)))
  | .sum operand => ((sumOf ((choice.arrange rows).map (operand.eval context))).sumValue).getD .null
  | .avg operand => (sumOf ((choice.arrange rows).map (operand.eval context))).averageValue
  | .jsonGroupArray operand binary => Json.groupOutput binary (Json.groupArray
    ((choice.arrange rows).map fun row =>
      (operand.eval context row, operand.givesJson context row)))
  | .jsonGroupObject label value binary => Json.groupOutput binary (Json.groupObject
    ((choice.arrange rows).map fun row =>
      (label.eval context row, value.eval context row, value.givesJson context row)))
  | .groupConcat operand separator => groupConcatValue
    ((choice.arrange rows).map fun row =>
      (operand.eval context row, separator.map (·.eval context row)))
  | .total operand => (sumOf ((choice.arrange rows).map (operand.eval context))).totalValue

/-- Whether an aggregate fails over the rows of one group, read in the arrangement of the choice
({name}`CallChoice.arrange`): {lit}`SUM` with an integer overflow that no later REAL input
cleared. Every other aggregate never fails. -/
def Aggregate.fails (context : EvalContext) (rows : List (List Value)) (choice : CallChoice := {}) :
    Aggregate → Bool
  | .sum operand => ((sumOf ((choice.arrange rows).map (operand.eval context))).sumValue).isNone
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => false

/-- The groups of rows by the values of the grouping terms, in the order in which
each group first appears. Two rows are in one group when each term's values compare
as equal under the term's collation. -/
def groups (context : EvalContext) (terms : List (Expr × Collation)) (rows : List (List Value)) : List (List (List Value)) :=
  let key := fun row => terms.map fun (term, _) => term.eval context row
  let same := fun first second => ((terms.map (·.2)).zip ((key first).zip (key second))).all
    fun (collation, a, b) => collation.compare a b == .eq
  (rows.foldl (fun found row => match found.findIdx? (fun group => group.head?.any (same row)) with
    | some index => found.modify index (· ++ [row])
    | none => found ++ [[row]]) [])

/-- One {lit}`ORDER BY` comparison under a collation: ascending, or descending when
{lit}`descending` is true. NULL is first in ascending order (R-12881-55998). -/
def compareTerm (descending : Bool) (collation : Collation) (a b : Value) : Ordering :=
  if descending then collation.compare b a else collation.compare a b

/-- The comparison of two lists of sort values, term by term, with one direction and one
collation per term; the first term that differs decides. A missing value reads as NULL. -/
def compareSort : List (Bool × Collation) → List Value → List Value → Ordering
  | [], _, _ => .eq
  | (descending, collation) :: orders, a, b =>
    (compareTerm descending collation (a.headD .null) (b.headD .null)).then (compareSort orders a.tail b.tail)

/-- The groups of an aggregate query: all rows as one group without {lit}`GROUP BY`,
also when there are none; else the groups of the grouping terms. -/
def queryGroups (context : EvalContext) (query : Query) (rows : List (List Value)) : List (List (List Value)) :=
  if query.groupBy.isEmpty then [rows] else groups context query.groupBy rows

/-- The primary-key cells of a row, in key order; a missing cell reads as NULL. -/
def _root_.Belay.Sqlite.Model.Table.keyCells (table : Table) (row : Row) : List Value :=
  table.shape.primaryKey.map fun position => row.values.getD position .null

/-- The rows of the table in the order of a full scan: rowid order, or for a
{lit}`WITHOUT ROWID` table primary-key order ({name}`compareSort` of {name}`Belay.Sqlite.Model.Table.keyCells`),
descending for {lit}`PRIMARY KEY DESC`, under the key columns' collations, as SQLite's key
b-tree gives them (ADR 0014, D4). -/
def _root_.Belay.Sqlite.Model.Table.scanRows (table : Table) : List Row :=
  if table.shape.withoutRowid then
    let directions := table.shape.primaryKey.map fun position =>
      (table.shape.primaryKeyDescending, (table.shape.columns[position]?.map (·.collation)).getD .binary)
    Bags.stableSort (fun a b => (compareSort directions (table.keyCells a) (table.keyCells b)).isLE) table.rows
  else Bags.stableSort (fun a b => decide (a.rowid ≤ b.rowid)) table.rows

/-- The rows of the table in scan order ({name}`Belay.Sqlite.Model.Table.scanRows`), as the source of a query. -/
def sourceRows (table : Table) : List (List Value) := table.scanRows.map Row.values

/-- The rows that the {lit}`WHERE` condition keeps: those where it is true. -/
def filtered (context : EvalContext) (query : Query) (rows : List (List Value)) : List (List Value) :=
  rows.filter fun row => query.filter.all fun condition => truthy (condition.eval context row)

end Belay.Sqlite.Model.Resolved
