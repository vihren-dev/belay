module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.ContextLaws
public import BelaySqliteDomain.Expressions.ExprEval
public import BelaySqliteDomain.Expressions.InValueLaws
public import BelaySqliteDomain.Expressions.Operations
public import BelaySqliteDomain.Forms.Exec
public import BelaySqliteDomain.Values.Exec
import BelaySqliteDomain.Expressions.EvaluationLaws
import BelaySqliteDomain.Values.Core.ValueLaws
import BelaySqliteDomain.Values.Scalar.FunctionLaws
import all BelaySqliteDomain.Expressions.EvaluationLaws
import all BelaySqliteDomain.Expressions.ExprEval
import all BelaySqliteDomain.Expressions.InValueLaws
import all BelaySqliteDomain.Expressions.Operations

public section

set_option doc.verso true

/-! The collation order lets proofs reason about sorting by SQL keys. -/

namespace Belay.Sqlite.Model

/-- For every collation, {name}`Collation.compare` is a transitive, oriented comparison, as
a sort and a grouping need: it is {name}`Value.compare` of the keys. -/
instance (collation : Collation) : Std.TransCmp collation.compare where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := Value.compare)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := Value.compare)

/-! Laws relating BINARY value equality to the built-in collations. -/


/-- For any two values, BINARY collation uses the comparison of the values themselves.
Proof sketch: unfold the two BINARY keys, which preserve the values. -/
theorem Collation.binary_compare_eq (first second : Value) :
    Collation.binary.compare first second = Value.compare first second := by rfl

/-- For every pair of values equal under BINARY comparison, every built-in collation
also compares them as equal. Proof sketch: equal ranks and byte strings settle text;
the other storage classes retain the BINARY comparison. -/
theorem Collation.compare_eq_of_binary {first second : Value} (equal : Value.compare first second = .eq)
    (collation : Collation) : collation.compare first second = .eq := by
  rcases Value.compare_eq_text equal with same | neither
  · subst second
    exact Std.ReflCmp.compare_self (cmp := collation.compare)
  have unchanged (value : Value) (other : ∀ bytes, value ≠ .text bytes) :
      collation.key value = value := by
    cases value <;> cases collation <;> first | rfl | exact absurd rfl (other _)
  rw [Collation.compare, unchanged first (fun bytes => (neither bytes).1),
    unchanged second (fun bytes => (neither bytes).2)]
  exact equal

/-- For every value and byte list, a BINARY comparison with the text of those bytes
gives equality exactly when the value is text with the same bytes. In particular,
NULL and numeric values never compare equal to text.
Proof sketch: BINARY keeps both values unchanged. Equal values compare
equal, and the alternative in {name}`Value.compare_eq_text` excludes text. -/
theorem Collation.binary_compare_text (value : Value) (bytes : List UInt8) :
    Collation.binary.compare value (.text bytes) = .eq ↔ value = .text bytes := by
  constructor
  · intro same
    have unchanged : Collation.binary.key value = value := by cases value <;> rfl
    rw [Collation.compare, unchanged] at same
    rcases Value.compare_eq_text (second := .text bytes) same with eq | neither
    · exact eq
    · exact absurd rfl (neither bytes).2
  · rintro rfl
    exact Std.ReflCmp.compare_self (cmp := Collation.binary.compare)

/-! Conditions comparing a column with a bound parameter under its affinity and collation. -/


/-- For every list of bindings and parameter number, convert the value at the
one-based position, defaulting to NULL. Proof sketch: unfold parameter lookup. -/
theorem parameterValue_eq (parameters : List Value) (number : Nat) :
    parameterValue parameters number = boundValue (parameters.getD (number - 1) .null) := by rfl

/-- For every list of supplied values and every one-based slot above its length,
{name}`parameterValue` returns NULL. Proof sketch: the lookup misses and the
default cell stays NULL when read. -/
theorem parameterValue_missing (values : List Value) (n : Nat) (missing : values.length < n) :
    parameterValue values n = .null := by
  simp [parameterValue_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (show values.length ≤ n - 1 by omega), boundValue]

/-- For every list, if the slot at a zero-based index contains REAL bits that encode
NaN, {name}`parameterValue` reads NULL at the corresponding one-based number.
Proof sketch: use the given lookup, then the NaN branch of {name}`boundValue`. -/
theorem parameterValue_nan (values : List Value) (i : Nat) (bits : UInt64)
    (present : values[i]? = some (.real bits)) (nan : (Float.ofBits bits).isNaN = true) :
    parameterValue values (i + 1) = .null := by
  simp [parameterValue_eq, List.getD_eq_getElem?_getD, present, boundValue, nan]

/-- The resolved condition {lit}`c = ?n` of a column: the column at a position compared with
parameter {lit}`n` under the affinity and the collation of the column. -/
def equalsParameter (cell : CatalogColumn) (position index : Nat) : Resolved.Expr :=
  .compare .eq (some cell.affinity) (.column position) (.parameter index) cell.collation

/-- For every column, position, parameter number, parameters and row: the condition
{name}`equalsParameter` is true when the cell of the row and the bound parameter are one value
that is not NULL, and the affinity leaves the value as it is. Proof sketch: unfold the comparison;
equal values are equal under every collation ({lit}`Collation.compare_eq_of_binary`). -/
theorem equalsParameter_true (cell : CatalogColumn) (position index : Nat) (parameters row : List Value)
    (stored : Value) (cellIs : row[position]?.getD .null = stored)
    (bound : boundValue (parameters[index - 1]?.getD .null) = stored) (notNull : stored.isNull = false)
    (same : Resolved.comparisonOperands (some cell.affinity) stored stored = (stored, stored)) :
    Resolved.truthy ((equalsParameter cell position index).eval (Resolved.EvalContext.bound parameters) row) =
      true := by
  simp [equalsParameter, Resolved.Expr.eval_compare, Resolved.Expr.eval_column,
    Resolved.Expr.eval_parameter, parameterValue, cellIs, bound, same]
  simp [Resolved.truthy_apply_ordinary, notNull, Comparison.holds, Collation.compare_eq_of_binary (Std.ReflCmp.compare_self (cmp := Value.compare))]

/-- For every column with INTEGER affinity and every integer, the affinity leaves a comparison of
the integer with itself as it is. Proof sketch: an integer is not text, so it stays a number. -/
theorem comparisonOperands_integer (cell : CatalogColumn) (value : Int) (integer : cell.affinity = .integer) :
    Resolved.comparisonOperands (some cell.affinity) (.integer value) (.integer value) =
      (.integer value, .integer value) := by
  simp [integer, Resolved.comparisonOperands, Resolved.numericOperand]

/-- For every column with TEXT affinity and every text, the affinity leaves a comparison of the text
with itself as it is. Proof sketch: a text stays text under TEXT affinity. -/
theorem comparisonOperands_text (cell : CatalogColumn) (value : List UInt8) (text : cell.affinity = .text) :
    Resolved.comparisonOperands (some cell.affinity) (.text value) (.text value) =
      (.text value, .text value) := by
  simp [text, Resolved.comparisonOperands, Value.isText, Value.store_text_text]

end Belay.Sqlite.Model

/-! The value laws of {lit}`x IN (SELECT c FROM u)` and {lit}`x NOT IN (SELECT c FROM u)` (task 20261027):
{name}`Belay.Sqlite.Model.Resolved.inValue` equals the disjunction of {lit}`x = c` over the candidates, or its NOT
({lit}`inValue_eq_equalsAny`); {lit}`IN` is true exactly when some comparison is true ({lit}`truthy_inValue_eq_any`);
and {lit}`NOT IN` equals the two-valued test of the correlated {lit}`NOT EXISTS`
({lit}`inValue_negated_eq_not_exists`) when {lit}`x` and every candidate are not NULL. -/

namespace Belay.Sqlite.Model.Resolved

/-- For all operands and a collation, the comparison {lit}`a = b` ({name}`Comparison.apply`) is true exactly when
neither operand is NULL and the collation sees them equal. Proof sketch: a NULL operand gives NULL, which is
not true, and else the comparison is 1 or 0 by the collation. -/
theorem truthy_apply_eq (a b : Value) (collation : Collation) :
    truthy (Comparison.eq.apply a b collation) = (!a.isNull && !b.isNull && collation.compare a b == .eq) := by
  unfold Comparison.apply
  cases ha : a.isNull <;> cases hb : b.isNull <;> simp [Comparison.holds, truthy_truth, truthy_null]

/-- For all operands and a collation, the comparison {lit}`a = b` is NULL exactly when an operand is NULL. Proof
sketch: a NULL operand gives NULL, and else the comparison is 1 or 0. -/
theorem isNull_apply_eq (a b : Value) (collation : Collation) :
    (Comparison.eq.apply a b collation).isNull = (a.isNull || b.isNull) := by
  unfold Comparison.apply
  cases ha : a.isNull <;> cases hb : b.isNull <;> simp

/-- For every affinity, collation, probe and candidate, the comparison {lit}`x = c` is true exactly when the
probe is not NULL and the candidate matches ({name}`inMatches`) under the comparison's affinity and
collation. Proof sketch: {name}`comparisonOperands_isNull` shows that the operands are NULL exactly when
the probe or the candidate is; {name}`truthy_apply_eq` then reads the comparison. -/
theorem truthy_equalsValue (affinity : Option Affinity) (collation : Collation) (value candidate : Value) :
    truthy (equalsValue affinity collation value candidate) = (!value.isNull && inMatches affinity collation value candidate) := by
  obtain ⟨left, right⟩ := comparisonOperands_isNull affinity value candidate
  unfold equalsValue compareValue inMatches
  rcases hp : comparisonOperands affinity value candidate with ⟨a, b⟩
  rw [hp] at left right
  simp only [truthy_apply_eq, left, right]
  cases value.isNull <;> simp

/-- For every affinity, collation, probe and candidate, the comparison {lit}`x = c` is NULL exactly when the probe
or the candidate is NULL. Proof sketch: {name}`comparisonOperands_isNull` shows that the operands are NULL
exactly then, and {name}`isNull_apply_eq` reads the comparison. -/
theorem isNull_equalsValue (affinity : Option Affinity) (collation : Collation) (value candidate : Value) :
    (equalsValue affinity collation value candidate).isNull = (value.isNull || candidate.isNull) := by
  obtain ⟨left, right⟩ := comparisonOperands_isNull affinity value candidate
  unfold equalsValue compareValue
  rcases hp : comparisonOperands affinity value candidate with ⟨a, b⟩
  rw [hp] at left right
  simp only [isNull_apply_eq, left, right]

/-- For every value and flags, the disjunction of a value with a result that is 1, NULL or 0 by two flags is 1 when
the value is true or the first flag is set, else NULL when the value is NULL or the second flag is set, else
0. Proof sketch: case analysis on the flags and on whether the value is NULL and true. -/
theorem or_flags (x : Value) (anyTrue anyNull : Bool) :
    x.or (if anyTrue then truth true else if anyNull then .null else truth false) =
      if (truthy x || anyTrue) then truth true else if (x.isNull || anyNull) then .null else truth false := by
  have onNull : x.isNull = true → truthy x = false := Value.truthy_of_isNull
  unfold Value.or
  cases anyTrue <;> cases anyNull <;> cases hx : truthy x <;> cases hn : x.isNull <;> simp_all [truthy_truth, truthy_null]

/-- For every list of candidates, the disjunction {name}`equalsAny` is 1 when some comparison is true, else NULL when
some comparison is NULL, else 0. Proof sketch: induction on the candidates, with {name}`or_flags` for the
step. -/
theorem equalsAny_eq (affinity : Option Affinity) (collation : Collation) (value : Value) (candidates : List Value) :
    equalsAny affinity collation value candidates =
      if candidates.any (fun candidate => truthy (equalsValue affinity collation value candidate)) then truth true
      else if candidates.any (fun candidate => (equalsValue affinity collation value candidate).isNull) then .null
      else truth false := by
  induction candidates with
  | nil => rfl
  | cons candidate rest ih =>
    unfold equalsAny at ih ⊢
    simp only [List.foldr_cons, ih, or_flags, List.any_cons]
    rfl

/-- **Value law.** For every affinity and collation of the {lit}`IN` test and of the comparison {lit}`=`, either
polarity, every probe and every list of candidates: if the {lit}`IN` test and the comparison match the same candidates
({name}`inMatches`), then {lit}`x IN (c1, ..., cn)` is the value of {lit}`x = c1 OR ... OR x = cn`
({name}`equalsAny`), and {lit}`x NOT IN (c1, ..., cn)` is the value of its {lit}`NOT`, also when a value is NULL. The two
sides are equal as values: for no candidate both are 0 ({lit}`IN`) or 1 ({lit}`NOT IN`); a NULL probe with a candidate
gives NULL for both; a match gives 1 ({lit}`IN`) or 0 ({lit}`NOT IN`); no match with a NULL candidate gives NULL; and no
match without a NULL candidate gives 0 ({lit}`IN`) or 1 ({lit}`NOT IN`). The agreement is needed only for a probe that is
not NULL, because a NULL probe gives NULL for both. Proof sketch: read both sides by cases ({name}`inValue_cases`,
{name}`equalsAny_eq`) and use {name}`truthy_equalsValue` and {name}`isNull_equalsValue` for the comparisons; each of the
cases gives equal values. -/
theorem inValue_eq_equalsAny (inAffinity : Option Affinity) (inCollation : Collation)
    (equalsAffinity : Option Affinity) (equalsCollation : Collation) (negated : Bool) (value : Value)
    (candidates : List Value)
    (agree : value.isNull = false → ∀ candidate ∈ candidates,
      inMatches inAffinity inCollation value candidate = inMatches equalsAffinity equalsCollation value candidate) :
    inValue inAffinity inCollation negated value candidates =
      if negated then (equalsAny equalsAffinity equalsCollation value candidates).not
      else equalsAny equalsAffinity equalsCollation value candidates := by
  rw [inValue_cases, equalsAny_eq]
  by_cases empty : candidates = []
  · subst empty; cases negated <;> rfl
  · have nonempty : candidates.isEmpty = false := by simpa [List.isEmpty_iff] using empty
    cases hv : value.isNull
    · rw [any_congr_of_mem (agree hv)]
      simp only [truthy_equalsValue, isNull_equalsValue, hv, nonempty, Bool.not_false, Bool.true_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
      cases negated <;> cases candidates.any (inMatches equalsAffinity equalsCollation value) <;>
        cases candidates.any (·.isNull) <;> simp [Value.not, truthy_truth]
    · obtain ⟨c, member⟩ := List.exists_mem_of_ne_nil _ empty
      have anyNull : candidates.any (fun c => (equalsValue equalsAffinity equalsCollation value c).isNull) = true :=
        List.any_eq_true.mpr ⟨c, member, by simp [isNull_equalsValue, hv]⟩
      have noTruthy : candidates.any (fun c => truthy (equalsValue equalsAffinity equalsCollation value c)) = false := by
        simp only [List.any_eq_false]
        exact fun c _ => by simp [truthy_equalsValue, hv]
      cases negated <;> simp [noTruthy, anyNull, nonempty, Value.not]

/-- **Truth of IN.** For the same affinities and collations, probe and candidates, when the {lit}`IN` test and the
comparison {lit}`=` match the same candidates, {lit}`x IN (c1, ..., cn)` is true exactly when some comparison
{lit}`x = ci` is true. It needs no premise on NULL: a NULL probe or a NULL candidate makes the comparison and the test
not true, and an empty list gives no true comparison. So a {lit}`WHERE` keeps a row for {lit}`IN` against
{lit}`EXISTS` of the comparisons. The values can differ: {lit}`IN` can be NULL where {lit}`EXISTS` is 0. Proof sketch:
{name}`inValue_eq_equalsAny` for the positive polarity, then {name}`equalsAny_eq` is 1 exactly when a comparison is
true. -/
theorem truthy_inValue_eq_any (inAffinity : Option Affinity) (inCollation : Collation)
    (equalsAffinity : Option Affinity) (equalsCollation : Collation) (value : Value) (candidates : List Value)
    (agree : value.isNull = false → ∀ candidate ∈ candidates,
      inMatches inAffinity inCollation value candidate = inMatches equalsAffinity equalsCollation value candidate) :
    truthy (inValue inAffinity inCollation false value candidates) =
      candidates.any (fun candidate => truthy (equalsValue equalsAffinity equalsCollation value candidate)) := by
  rw [inValue_eq_equalsAny inAffinity inCollation equalsAffinity equalsCollation false value candidates agree]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [equalsAny_eq]
  by_cases some : candidates.any (fun candidate => truthy (equalsValue equalsAffinity equalsCollation value candidate))
  · simp [some, truthy_truth]
  · have none_ : candidates.any (fun candidate => truthy (equalsValue equalsAffinity equalsCollation value candidate)) =
        false := by simpa using some
    rw [none_]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp [truthy_truth, truthy_null]

/-- **Filter form of the value law.** If the probe is not NULL and no candidate is NULL, and the {lit}`IN` test and the
comparison {lit}`=` match the same candidates ({name}`inMatches`), then {lit}`x NOT IN (c1, ..., cn)` is the value 1 when no
comparison {lit}`x = ci` is true and 0 otherwise: the value of the correlated {lit}`NOT EXISTS` over the candidates. When
the probe is NULL, {lit}`NOT IN` of a non-empty list is NULL and {lit}`NOT EXISTS` is 1. When a candidate is NULL and no
other candidate matches, {lit}`NOT IN` is NULL and {lit}`NOT EXISTS` is 1. Proof sketch: with no NULL, the
branches of {name}`inValue` that give NULL do not apply, and the others give 1 or 0 by whether a candidate matches
({name}`truthy_equalsValue`). -/
theorem inValue_negated_eq_not_exists (inAffinity : Option Affinity) (inCollation : Collation)
    (equalsAffinity : Option Affinity) (equalsCollation : Collation) (value : Value) (candidates : List Value)
    (probe : value.isNull = false) (candidatesKnown : ∀ candidate ∈ candidates, candidate.isNull = false)
    (agree : ∀ candidate ∈ candidates,
      inMatches inAffinity inCollation value candidate = inMatches equalsAffinity equalsCollation value candidate) :
    inValue inAffinity inCollation true value candidates =
      truth (!candidates.any (fun candidate => truthy (equalsValue equalsAffinity equalsCollation value candidate))) := by
  have noNull : candidates.any (·.isNull) = false := by
    simp only [List.any_eq_false]
    exact fun c h => by simp [candidatesKnown c h]
  rw [inValue_cases, any_congr_of_mem agree]
  simp only [truthy_equalsValue, probe, Bool.not_false, Bool.true_and, noNull]
  by_cases empty : candidates = []
  · subst empty; rfl
  · have nonempty : candidates.isEmpty = false := by simpa [List.isEmpty_iff] using empty
    cases candidates.any (inMatches equalsAffinity equalsCollation value) <;> simp [nonempty]

/-! The comparison of an integer probe (task 20261027, structural premises). When the probe of
{lit}`x IN (SELECT c FROM u)` is an integer and the comparison affinity is not TEXT, the {lit}`IN` test and the
correlated comparison {lit}`u.c = x` match the same candidates, whatever type, affinity and collation the
candidates have. The collation never matters, because an integer is less than every TEXT and no collation
changes an integer. The comparison affinity is not TEXT when one operand has INTEGER affinity, as a rowid alias
column has. The same holds for every comparison operator and for an integer on either side
({lit}`compareValue_integer_collation_free`). -/


/-- For every collation, integer and value, the collation compares the integer with the value as BINARY does.
Proof sketch: no collation changes an integer or a value that is not TEXT; a TEXT is greater than the
integer under every collation, because the storage class decides before the bytes. -/
theorem compare_integer_collation_free (collation : Collation) (number : Int) (value : Value) :
    collation.compare (.integer number) value = Collation.binary.compare (.integer number) value := by
  have keyed : collation.key (.integer number) = .integer number := by cases collation <;> rfl
  cases value with
  | text bytes =>
    have above := Value.compare_integer_text number
    unfold Collation.compare
    rw [keyed]
    cases collation <;> simp only [Collation.key, above]
  | null | integer _ | real _ | blob _ => unfold Collation.compare; rw [keyed]; cases collation <;> rfl

/-- For every affinity other than TEXT, every integer and every value, {name}`comparisonOperands` keeps the
integer as its left operand. Proof sketch: NUMERIC, INTEGER and REAL affinity leave an integer as it is
({name}`numericOperand`), and BLOB or no affinity change nothing. -/
theorem comparisonOperands_integer_fst {affinity : Option Affinity} (notText : affinity ≠ some .text)
    (number : Int) (value : Value) : (comparisonOperands affinity (.integer number) value).1 = .integer number := by
  rcases affinity with _ | affinity
  · rfl
  · cases affinity <;> first | rfl | exact absurd rfl notText

/-- **Structural lemma.** For every affinity other than TEXT, every integer probe, every candidate and every two
collations, the {lit}`IN` test with the first collation matches the candidate exactly when the test with the
second collation matches it. So an {lit}`IN` test and a comparison {lit}`=` with the same affinity that have
different collations (for example NOCASE and BINARY), match the same candidates for an integer probe. A
candidate that is NULL matches in neither. Proof sketch: the left operand stays the integer
({name}`comparisonOperands_integer_fst`), and a collation compares an integer as BINARY does
({name}`compare_integer_collation_free`). -/
theorem inMatches_integer_collation_free {affinity : Option Affinity} (notText : affinity ≠ some .text)
    (first second : Collation) (number : Int) (candidate : Value) :
    inMatches affinity first (.integer number) candidate = inMatches affinity second (.integer number) candidate := by
  unfold inMatches
  rcases hp : comparisonOperands affinity (.integer number) candidate with ⟨a, b⟩
  have left := comparisonOperands_integer_fst notText number candidate
  rw [hp] at left
  simp only at left
  simp only [left, compare_integer_collation_free]

/-- For every affinity and two values, {name}`comparisonOperands` of the swapped values is the swapped result.
Proof sketch: each affinity applies the same change to both operands, and TEXT affinity decides by whether
either operand is TEXT, which does not depend on the order. -/
theorem comparisonOperands_swap (affinity : Option Affinity) (left right : Value) :
    comparisonOperands affinity right left =
      ((comparisonOperands affinity left right).2, (comparisonOperands affinity left right).1) := by
  rcases affinity with _ | affinity
  · rfl
  · cases affinity <;> simp [comparisonOperands, Bool.or_comm] <;> split <;> rfl

/-- For every affinity, collation and two values, the comparison {lit}`l = r` is the value of {lit}`r = l`. Proof
sketch: the operands swap ({name}`comparisonOperands_swap`), a NULL operand makes both NULL, and a collation
sees equal operands in either order. -/
theorem equalsValue_comm (affinity : Option Affinity) (collation : Collation) (left right : Value) :
    equalsValue affinity collation left right = equalsValue affinity collation right left := by
  unfold equalsValue compareValue
  rw [comparisonOperands_swap affinity left right]
  rcases comparisonOperands affinity left right with ⟨a, b⟩
  simp only
  unfold Comparison.apply
  have swap := Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := a) (b := b)
  have same : (collation.compare b a == .eq) = (collation.compare a b == .eq) := by
    rw [swap]; cases collation.compare b a <;> rfl
  simp only [Comparison.holds, same, Bool.or_comm]

/-- For every collation, value and integer, the collation compares the value with the integer as BINARY does.
Proof sketch: the order is antisymmetric ({name}`Std.OrientedCmp.eq_swap`), so this is
{name}`compare_integer_collation_free` for the swapped operands. -/
theorem compare_collation_free_integer (collation : Collation) (value : Value) (number : Int) :
    collation.compare value (.integer number) = Collation.binary.compare value (.integer number) := by
  rw [Std.OrientedCmp.eq_swap (cmp := collation.compare), Std.OrientedCmp.eq_swap (cmp := Collation.binary.compare),
    compare_integer_collation_free]

/-- For every affinity other than TEXT, every value and every integer, {name}`comparisonOperands` keeps the
integer as its right operand. Proof sketch: {name}`comparisonOperands_swap` and
{name}`comparisonOperands_integer_fst`. -/
theorem comparisonOperands_integer_snd {affinity : Option Affinity} (notText : affinity ≠ some .text)
    (value : Value) (number : Int) : (comparisonOperands affinity value (.integer number)).2 = .integer number := by
  rw [comparisonOperands_swap affinity (.integer number) value]
  exact comparisonOperands_integer_fst notText number value

/-- For two collations {lit}`first` and {lit}`second` that order two given values the same way, every comparison
operator gives the same value for these values under {lit}`first` and under {lit}`second`. With {lit}`second` = BINARY
it says that a collation that compares the values as BINARY does gives the BINARY result. Proof sketch: {name}`Comparison.apply` uses the collation only through its
order of the two values. -/
theorem Comparison.apply_congr_compare (operator : Comparison) (left right : Value) {first second : Collation}
    (same : first.compare left right = second.compare left right) :
    operator.apply left right first = operator.apply left right second := by
  unfold Comparison.apply
  cases operator <;> simp [same]

/-- **Structural lemma for every comparison.** For every comparison operator ({lit}`=`, {lit}`<>`, {lit}`<`, {lit}`<=`,
{lit}`>`, {lit}`>=`), every affinity other than TEXT, every integer on the left, every value on the right, and every two
collations, {name}`compareValue` gives the same value under both collations. The same holds with the integer on the
right ({lit}`compareValue_collation_free_integer`). So a comparison with an integer operand does not depend on the
collation, whatever the other operand is. A NULL operand gives NULL for both. Proof sketch: the affinity keeps the integer
({name}`comparisonOperands_integer_fst`), and the collation compares an integer as BINARY does
({name}`compare_integer_collation_free`); the operator reads the collation only through that order
({name}`Comparison.apply_congr_compare`). -/
theorem compareValue_integer_collation_free (operator : Comparison) {affinity : Option Affinity}
    (notText : affinity ≠ some .text) (first second : Collation) (number : Int) (value : Value) :
    compareValue operator affinity first (.integer number) value =
      compareValue operator affinity second (.integer number) value := by
  unfold compareValue
  rcases hp : comparisonOperands affinity (.integer number) value with ⟨a, b⟩
  have left := comparisonOperands_integer_fst notText number value
  rw [hp] at left
  simp only at left
  subst left
  exact Comparison.apply_congr_compare _ _ _
    ((compare_integer_collation_free first number b).trans (compare_integer_collation_free second number b).symm)

/-- The same as {name}`compareValue_integer_collation_free` for an integer on the right. Proof sketch: as there, with
{name}`comparisonOperands_integer_snd` and {name}`compare_collation_free_integer`. -/
theorem compareValue_collation_free_integer (operator : Comparison) {affinity : Option Affinity}
    (notText : affinity ≠ some .text) (first second : Collation) (value : Value) (number : Int) :
    compareValue operator affinity first value (.integer number) =
      compareValue operator affinity second value (.integer number) := by
  unfold compareValue
  rcases hp : comparisonOperands affinity value (.integer number) with ⟨a, b⟩
  have right := comparisonOperands_integer_snd notText value number
  rw [hp] at right
  simp only at right
  subst right
  exact Comparison.apply_congr_compare _ _ _
    ((compare_collation_free_integer first a number).trans (compare_collation_free_integer second a number).symm)

end Belay.Sqlite.Model.Resolved
