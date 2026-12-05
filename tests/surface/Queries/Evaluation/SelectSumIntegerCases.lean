import SelectSumInstances

set_option doc.verso true

/-! The integer laws of the {lit}`sum` claims of A09 (ADR 0027): the free-input {lit}`sum` laws of
the simp set {lit}`sql_simp` turn the claim for a column of integers into the exact integer sum,
with an instance on {name}`SelectSumCases.smallLedger`. -/

namespace SelectSumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

variable (context : Resolved.EvalContext) (rows : List ResultRow) (operand : Resolved.Expr)
variable (cells : ∀ value ∈ rows.map (operand.eval context),
  value = .null ∨ ∃ number, value = .integer number)
include cells

/-- For every context, rows and operand whose value on each row is NULL or an integer, {lit}`sum`
of the operand fails exactly when some prefix of the integer values has a sum outside the 64-bit
range. Proof sketch: {lit}`sql_simp` applies the sum-failure equation and the integer-prefix law.
-/
theorem integer_sum_failure :
    (Resolved.Aggregate.sum operand).fails context rows = true ↔
      ∃ k, fitsInt64Range
        ((integerCells (rows.map (operand.eval context))).take k).sum = false := by
  simp (disch := assumption) only [sql_simp]

/-- For every context, rows and operand whose value on each row is NULL or an integer, and every
prefix of whose integer values has a sum in the 64-bit range, {lit}`sum` of the operand is NULL
when there is no integer value and otherwise the exact sum of the integer values. Proof sketch:
{lit}`sql_simp` applies the aggregate-value equation and the exact-fold law. -/
theorem integer_sum_value
    (fits : ∀ k,
      fitsInt64Range ((integerCells (rows.map (operand.eval context))).take k).sum = true) :
    (Resolved.Aggregate.sum operand).eval context rows =
      if integerCells (rows.map (operand.eval context)) = [] then .null
      else .integer (integerCells (rows.map (operand.eval context))).sum := by
  simp (disch := assumption) only [sql_simp, Option.getD_some]

omit cells

/-- For every ledger with integer or NULL cents, if no order overflows, every ranked result has
the exact integer sum or NULL when there are no integers. Proof sketch: {name}`sumCents_results`
gives an arrangement. Apply {name}`sum_value_of_never` to it. -/
theorem integer_cents (db : Database) (env : Env) {position index : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (column : columnPosition table.columns (name! "cents") = some index)
    (cells : ∀ value ∈ centsOf (scanOf db position table) index,
      value = .null ∨ ∃ number, value = .integer number)
    (never : sumOrderTest (centsOf (scanOf db position table) index) = some .never) :
    (db.run (query sumCents sumCents_one) env).returnsResult (· = orderedResult [[
      if integerCells (centsOf (scanOf db position table) index) = [] then .null
      else .integer (integerCells (centsOf (scanOf db position table) index)).sum]]) := by
  refine (sumCents_results db env found column never).mono ?_
  rintro _ ⟨arranged, perm, rfl⟩
  rw [Resolved.Aggregate.eval_sum, sum_value_of_never _ perm cells never, Option.getD_some]

/-- Every result on the two-row ledger contains 30. The sum succeeds. -/
example : (smallLedger.run (query sumCents sumCents_one)).returnsResult
    (· = orderedResult [[.integer 30]]) ∧ ¬ Fails sumCents smallLedger := by decide +kernel

/-- {lit}`sum` skips NULL and keeps a fitting integer sum exact. -/
example : (sumOf [.null, .integer 10, .integer (-3)]).sumValue = some (.integer 7) := by
  decide +kernel

/-- With no integer input {lit}`sum` returns NULL. -/
example : (sumOf [.null, .null]).sumValue = some .null := by decide +kernel

/-- A fitting sum has no overflowing prefix, so the failure equivalence has a negative instance. -/
example :
    ¬ ∃ k, fitsInt64Range
      ((integerCells [.null, .integer 10, .integer (-3)]).take k).sum = false := by
  intro outside
  exact (by decide +kernel : ¬ (sumOf [.null, .integer 10, .integer (-3)]).sumValue.isNone)
    ((sumOf_fails_iff _ (by simp)).mpr outside)

#print axioms integer_sum_failure
#print axioms integer_sum_value
#print axioms integer_cents

end SelectSumCases
