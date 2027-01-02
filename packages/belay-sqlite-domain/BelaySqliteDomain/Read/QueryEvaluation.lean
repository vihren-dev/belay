module

public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Values.Exec -- shake: keep
public import BelaySqliteDomain.Support.Rank
public import BelaySqliteDomain.Support.Sort

@[expose] public section

set_option doc.verso true

/-! SQLite's {lit}`SUM` and {lit}`AVG` (ADR 0012, slice 2), ported from {lit}`sumStep`,
{lit}`sumFinalize` and {lit}`avgFinalize` of the pinned 3.51.0 source. The sum stays an
exact integer while every input is an integer and the sum fits in 64 bits. After a
REAL input or an integer overflow, it continues as a Kahan-Babuska-Neumaier sum of
doubles. An integer overflow that no later REAL input follows makes {lit}`SUM` fail with
{lit}`integer overflow`; {lit}`AVG` never fails. -/

namespace Belay.Sqlite.Model

/-- An input of {lit}`SUM` after {lit}`sqlite3_value_numeric_type`: an integer, or a
double that the approximate sum adds. -/
inductive SumInput where
  /-- An INTEGER, or TEXT that reads as one. -/
  | integer (value : Int)
  /-- A REAL, TEXT that reads as a REAL or not as a number, or a BLOB, with its double. -/
  | double (value : Float)

/-- The input that a non-NULL value gives to {lit}`SUM`. TEXT gets numeric affinity
({lit}`applyNumericAffinity`): text whose {name}`atof` code is 1 and that equals an
integer, or that {name}`atoi64` reads whole, is that integer; other numeric text is its
double; text that is not a number keeps its {name}`atof` double. A BLOB adds its
{name}`atof` double. -/
def Value.sumInput? : Value → Option SumInput
  | .null => none
  | .integer value => some (.integer value)
  | .real bits => some (.double (Float.ofBits bits))
  | .blob bytes => some (.double (atof bytes).1)
  | .text bytes =>
    let (double, code) := atof bytes
    let whole := realToI64 double
    if code == 1 && realSameAsInt double whole then some (.integer whole)
    else if code == 1 && (atoi64 bytes).2 == 0 then some (.integer (atoi64 bytes).1)
    else some (.double double)

/-- The state of {lit}`SUM` and {lit}`AVG`: the number of inputs, the exact integer sum,
whether the sum is approximate, whether an integer overflow is pending, and the
approximate sum with its error term. -/
structure SumState where
  /-- The number of non-NULL inputs. -/
  count : Nat := 0
  /-- The exact sum of the integer inputs while the sum is exact. -/
  integerSum : Int := 0
  /-- Whether the sum continues in doubles. -/
  approximate : Bool := false
  /-- Whether an integer overflow happened and no REAL input followed it. -/
  overflow : Bool := false
  /-- The approximate sum. -/
  sum : Float := 0
  /-- The error term of the approximate sum. -/
  error : Float := 0

/-- The magnitude from which an integer enters the approximate sum in two parts:
{lit}`2^52`. -/
def kbnSplitBound : Int := 2 ^ 52

/-- The part of an integer below {lit}`16384` in magnitude, with the sign of the integer,
that {lit}`SUM` adds separately from the rest. -/
def kbnSmallPart (value : Int) : Int := value.tmod 16384

/-- One Kahan-Babuska-Neumaier step ({lit}`kahanBabuskaNeumaierStep`). -/
def SumState.addDouble (state : SumState) (value : Float) : SumState :=
  let total := state.sum + value
  let error := if state.sum.abs > value.abs then state.error + ((state.sum - total) + value)
    else state.error + ((value - total) + state.sum)
  { state with sum := total, error }

/-- Add an integer to the approximate sum ({lit}`kahanBabuskaNeumaierStepInt64`): an
integer at least {name}`kbnSplitBound` in magnitude enters in two parts. -/
def SumState.addInteger (state : SumState) (value : Int) : SumState :=
  if value ≤ -kbnSplitBound || value ≥ kbnSplitBound then
    let small := kbnSmallPart value
    (state.addDouble (Float.ofInt (value - small))).addDouble (Float.ofInt small)
  else state.addDouble (Float.ofInt value)

/-- Start the approximate sum from the exact integer sum
({lit}`kahanBabuskaNeumaierInit`). -/
def SumState.startApproximate (state : SumState) : SumState :=
  let value := state.integerSum
  if value ≤ -kbnSplitBound || value ≥ kbnSplitBound then
    let small := kbnSmallPart value
    { state with approximate := true, sum := Float.ofInt (value - small), error := Float.ofInt small }
  else { state with approximate := true, sum := Float.ofInt value, error := 0 }

/-- One input of {lit}`SUM` or {lit}`AVG` ({lit}`sumStep`). -/
def SumState.add (state : SumState) (value : Value) : SumState :=
  match value.sumInput? with
  | none => state
  | some input =>
    let state := { state with count := state.count + 1 }
    match input, state.approximate with
    | .integer value, false =>
      if fitsInt64Range (state.integerSum + value) then { state with integerSum := state.integerSum + value }
      else ({ state.startApproximate with overflow := true }).addInteger value
    | .integer value, true => state.addInteger value
    | .double value, false => state.startApproximate.addDouble value
    | .double value, true => { state with overflow := false }.addDouble value

/-- Whether a double is an infinity or a NaN ({lit}`sqlite3IsOverflow`). -/
def doubleOverflows (value : Float) : Bool := value.isInf || value.isNaN

/-- The approximate total with its error term, unless the error term overflows. -/
def SumState.approximateTotal (state : SumState) : Float :=
  if doubleOverflows state.error then state.sum else state.sum + state.error

/-- The value of {lit}`SUM` ({lit}`sumFinalize`): NULL without inputs, the exact integer
sum, or the approximate total. {lean}`(none : Option Value)` stands for the
{lit}`integer overflow` error. -/
def SumState.sumValue (state : SumState) : Option Value :=
  if state.count == 0 then some .null
  else if !state.approximate then some (.integer state.integerSum)
  else if state.overflow then none
  else some (realValue state.approximateTotal)

/-- The value of {lit}`AVG` ({lit}`avgFinalize`): NULL without inputs, else the total as a
double divided by the number of inputs. -/
def SumState.averageValue (state : SumState) : Value :=
  if state.count == 0 then .null
  else
    let total := if state.approximate then state.approximateTotal else Float.ofInt state.integerSum
    realValue (total / Float.ofNat state.count)

/-- The value of {lit}`TOTAL` ({lit}`totalFinalize`): the total as a REAL, {lit}`0.0` without
inputs; it never fails, because an integer overflow only makes the sum approximate. -/
def SumState.totalValue (state : SumState) : Value :=
  realValue (if state.approximate then state.approximateTotal else Float.ofInt state.integerSum)

/-- The state of {lit}`SUM` or {lit}`AVG` after a list of values. -/
def sumOf (values : List Value) : SumState := values.foldl SumState.add {}

/-!
# The certificate of one query block

The list evaluator of a query block makes a choice at each step that reads a list in an order
that SQLite does not fix. A certificate holds these choices as finite data. The evaluator takes
the certificate as an argument, and the default certificate {lit}`{}` gives the rows, faults and
flags of the evaluator without a choice: the scan order, the first row, the stable sort.

Each field is optional or a list of keyed entries, and a missing entry stands for the default
choice. So a certificate names only the choices that differ from the default, and a later field,
for example the certificates of the subqueries of a block, does not change the users of the
present fields. The key of a group is the list of its rows in the order that the evaluator lists
them ({lit}`queryGroups`), so an entry applies only to a group with exactly these rows in this
order. The key of a call is the call, and the key of a reader is the position of its result column
or {lit}`ORDER BY` term in the query.
-/

namespace Resolved

/-- A result row with its sort values. -/
abbrev Record := List Value × List Value

/-- The choice of one aggregate call over the rows of its group.

For example, {lean}`({ rows := some [[.integer 2], [.integer 1]] } : CallChoice)` makes
{lit}`group_concat` read the second row first. When the call does not need a choice, use
{lean}`({} : CallChoice)`. -/
structure CallChoice where
  /-- The arrangement of the rows of the group that the call reads (P4), or
  {lean}`(none : Option (List (List Value)))` for the rows in the order of the group. -/
  rows : Option (List (List Value)) := none
  /-- The value of a {lit}`min` or {lit}`max` call: a member of the class of values that compare
  equal to the extremum (P5), or {lean}`(none : Option Value)` for the first member of the class
  in the arrangement. -/
  member : Option Value := none
  deriving Repr, DecidableEq

/-- The rows that a call reads: the arrangement of the choice, or the rows of the group. -/
def CallChoice.arrange (choice : CallChoice) (rows : List (List Value)) : List (List Value) :=
  choice.rows.getD rows

/-- The value that a {lit}`min` or {lit}`max` call gives: the member of the choice, or the
extremum {lit}`value` of the arrangement. -/
def CallChoice.pick (choice : CallChoice) (value : Value) : Value :=
  choice.member.getD value

/-- The choices of one group of an aggregate query: the choice of each aggregate call, and the
row of the group that each reader of D2 reads (P6). A reader without an entry reads the row of the
evaluator: the row of the deciding call ({lit}`Query.groupRow`), or the first row of the group
for a column of {lit}`Query.firstRowColumns`. Use {lean}`({} : GroupCertificate)` for the default
of each choice. -/
structure GroupCertificate where
  /-- The choice of each call of {lit}`Query.aggregates`, the calls that the expressions name,
  keyed by the call. -/
  calls : List (Aggregate × CallChoice) := []
  /-- The choice of each aggregate result column, keyed by the position of the column. -/
  columns : List (Nat × CallChoice) := []
  /-- The row that each scalar result column reads, keyed by the position of the column. -/
  columnRows : List (Nat × List Value) := []
  /-- The row that the {lit}`HAVING` condition reads. -/
  havingRow : Option (List Value) := none
  /-- The row that each {lit}`ORDER BY` term with an expression reads, keyed by the position of
  the term. -/
  orderRows : List (Nat × List Value) := []
  deriving Repr, DecidableEq

/-- The choice of a call that the expressions of the query name. -/
def GroupCertificate.call (choice : GroupCertificate) (call : Aggregate) : CallChoice :=
  (choice.calls.lookup call).getD {}

/-- The choice of the aggregate result column at position {lit}`index`. -/
def GroupCertificate.columnCall (choice : GroupCertificate) (index : Nat) : CallChoice :=
  (choice.columns.lookup index).getD {}

/-- The row that the scalar result column at position {lit}`index` reads; {lit}`row` without an
entry. -/
def GroupCertificate.columnRow (choice : GroupCertificate) (index : Nat) (row : List Value) :
    List Value :=
  (choice.columnRows.lookup index).getD row

/-- The row that {lit}`HAVING` reads; {lit}`row` without an entry. -/
def GroupCertificate.havingRowOr (choice : GroupCertificate) (row : List Value) : List Value :=
  choice.havingRow.getD row

/-- The row that the {lit}`ORDER BY` term at position {lit}`index` reads; {lit}`row` without an
entry. -/
def GroupCertificate.orderRow (choice : GroupCertificate) (index : Nat) (row : List Value) :
    List Value :=
  (choice.orderRows.lookup index).getD row

/-- The certificate of one query block without a subquery: each choice that a step of the block
makes over a list that SQLite does not order (ADR 0035, D1, D4).

The order inside a tie group of the result (P8) is not a separate choice of a certificate: a
ranked result keeps each tie group as a bag. An arrangement of {lit}`ties` also sets that order, and
it can change which rows {lit}`OFFSET` and {lit}`LIMIT` take. Two certificates give the same ranked
result when their results have the same rows in each tie group. When the user does not need a
choice, use {lean}`({} : BlockCertificate)`, which gives the sample. -/
structure BlockCertificate where
  /-- The choices of each group of an aggregate query, keyed by the rows of the group as the
  evaluator lists them ({lit}`queryGroups`). -/
  groups : List (List (List Value) × GroupCertificate) := []
  /-- The arrangement of the records before {lit}`SELECT DISTINCT` keeps the first record of
  each class (P2), or {lean}`(none : Option (List Record))` for the records in the order of the
  evaluator. -/
  distinct : Option (List Record) := none
  /-- Arrangements of tie groups of the sorted records, before {lit}`OFFSET` and {lit}`LIMIT`
  take their rows (P1). Each entry replaces the tie group of which it is a permutation. -/
  ties : List (List Record) := []
  deriving Repr, DecidableEq

/-- The default certificate has no choices: each group has its default choices, the records
stay in the order of the evaluator before {lit}`SELECT DISTINCT`, and no tie group is
rearranged. -/
instance : Inhabited BlockCertificate := ⟨{}⟩

/-- The choices of the group with the rows {lit}`group`, or the default choices without an
entry. -/
def BlockCertificate.group (certificate : BlockCertificate) (group : List (List Value)) :
    GroupCertificate :=
  (certificate.groups.lookup group).getD {}

/-- The sorted records with each tie group arranged as {lit}`ties` gives: each tie group of
{lit}`sorted` under {lit}`tie` ({name}`Bags.Ranked.tieGroups`) is replaced by the first entry of
{lit}`ties` that is a permutation of it, if one exists. Without entries the records stay as they
are. -/
def arrangeTies (tie : Record → Record → Bool) : List (List Record) → List Record → List Record
  | [], sorted => sorted
  | ties@(_ :: _), sorted => ((Bags.Ranked.tieGroups tie sorted).map fun group =>
      (ties.find? (·.isPerm group)).getD group).flatten

/-! The Expressions and Queries levels of ADR 0012, slice 1 and amendments 2 and 3: the
value of an expression over one row, and the result rows of a query over its source
rows ({lit}`QueryOperations.lean` joins the tables into the source rows; a joined row is the
concatenation of the cells of its tables). The steps follow the ADR in order: the
{lit}`WHERE` filter, the groups, the result columns, a stable sort by the
{lit}`ORDER BY` terms, and the {lit}`OFFSET` and {lit}`LIMIT` window. -/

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

/-- Compare rows by rowid for ordinary SQLite tables. -/
def rowidLe (a b : Row) : Bool := decide (a.rowid ≤ b.rowid)

/-- Rowid order is transitive, including on rows with equal keys. -/
private theorem rowidLe_trans (a b c : Row) : rowidLe a b → rowidLe b c → rowidLe a c := by
  simp only [rowidLe, decide_eq_true_eq]
  exact Int.le_trans

/-- At least one of the two rowid comparisons succeeds for any pair of rows. -/
private theorem rowidLe_total (a b : Row) : (rowidLe a b || rowidLe b a) = true := by
  simp only [rowidLe, Bool.or_eq_true, decide_eq_true_eq]
  exact Int.le_total a.rowid b.rowid

/-- A list with strictly increasing rowids has at most one row at each rowid.
For any two different positions, one rowid must be smaller than the other. -/
private theorem rowid_injective {rows : List Row}
    (ordered : Bags.adjacent (fun a b => decide (a.rowid < b.rowid)) rows) :
    ∀ ⦃x⦄, x ∈ rows → ∀ ⦃y⦄, y ∈ rows → x.rowid = y.rowid → x = y := by
  have strict (a b c : Row) : decide (a.rowid < b.rowid) → decide (b.rowid < c.rowid) →
      decide (a.rowid < c.rowid) := by
    simp only [decide_eq_true_eq]
    exact Int.lt_trans
  have pairs := (Bags.adjacent_iff_pairwise strict rows).mp ordered
  simp only [decide_eq_true_eq] at pairs
  exact List.Pairwise.forall_of_forall_of_flip (R := fun x y : Row => x.rowid = y.rowid → x = y)
    (fun _ _ _ => rfl) (pairs.imp fun lt eq => absurd eq (Int.ne_of_lt lt))
    (pairs.imp fun lt eq => absurd eq.symm (Int.ne_of_lt lt))

/-- Compiled version of {name}`Table.scanRows`. Use the original scan for tables
without rowids or with duplicate rowids. For example, an ordered list of unique
rowids needs no sorting. Use {name}`Table.scanRows` in proofs. -/
def _root_.Belay.Sqlite.Model.Table.scanRowsFast (table : Table) : List Row :=
  if table.shape.withoutRowid then table.scanRows
  else
    let sorted := Bags.sortIfNeeded rowidLe table.rows
    if Bags.adjacent (fun a b => decide (a.rowid < b.rowid)) sorted then sorted
    else table.scanRows

/-- For every table, {name}`Table.scanRows` and {name}`Table.scanRowsFast` return
the same rows in the same order. Only the strictly increasing case changes.
The two sorted permutations agree because a rowid identifies at most one row. -/
@[csimp] theorem _root_.Belay.Sqlite.Model.Table.scanRows_eq_scanRowsFast :
    @Table.scanRows = @Table.scanRowsFast := by
  funext table
  simp only [Table.scanRowsFast, Bags.sortIfNeeded_eq rowidLe_trans]
  split
  · rfl
  · rename_i ordinary
    split
    · rename_i unique
      rw [Table.scanRows, ite_eq_right ordinary]
      have perm := (Bags.stableSort_perm rowidLe table.rows).trans
        (List.mergeSort_perm table.rows rowidLe).symm
      refine List.Perm.eq_of_pairwise ?_ (Bags.stableSort_sorted rowidLe rowidLe_trans rowidLe_total _)
        (List.pairwise_mergeSort rowidLe_trans rowidLe_total _) perm
      intro a b ha hb ab ba
      simp only [rowidLe, decide_eq_true_eq] at ab ba
      exact rowid_injective unique (perm.subset ha) hb (Int.le_antisymm ab ba)
    · rfl

/-- The rows of the table in scan order ({name}`Belay.Sqlite.Model.Table.scanRows`), as the source of a query. -/
def sourceRows (table : Table) : List (List Value) := table.scanRows.map Row.values

/-- The rows that the {lit}`WHERE` condition keeps: those where it is true. -/
def filtered (context : EvalContext) (query : Query) (rows : List (List Value)) : List (List Value) :=
  rows.filter fun row => query.filter.all fun condition => truthy (condition.eval context row)

end Resolved

end Belay.Sqlite.Model
