import SelectSumInstances

set_option doc.verso true
set_option sql.check false

/-! The integer laws of the {lit}`sum` claims of A09 (ADR 0027): the free-input {lit}`sum` laws of
the simp set {lit}`sql_simp` turn the claim for a column of integers into the exact integer sum,
with an instance on {name}`SelectSumCases.smallLedger`. -/

namespace SelectSumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- For every context, rows and operand whose value on each row is NULL or an integer,
{lit}`sum` of the operand fails exactly when some prefix of the integer values has a sum outside the
64-bit range. Proof sketch: {lit}`sql_simp` applies the sum-failure equation and the
integer-prefix law. -/
theorem integer_sum_failure (context : Resolved.EvalContext) (rows : List (List Value))
    (operand : Resolved.Expr)
    (cells : ∀ value ∈ rows.map (operand.eval context),
      value = .null ∨ ∃ number, value = .integer number) :
    (Resolved.Aggregate.sum operand).fails context rows = true ↔
      ∃ k, fitsInt64Range
        ((integerCells (rows.map (operand.eval context))).take k).sum = false := by
  simp (disch := assumption) only [sql_simp]

/-- For every context, rows and operand whose value on each row is NULL or an integer, and every
prefix of whose integer values has a sum in the 64-bit range, {lit}`sum` of the operand is NULL
when there is no integer value and otherwise the exact sum of the integer values. Proof sketch:
{lit}`sql_simp` applies the aggregate-value equation and the exact-fold law. -/
theorem integer_sum_value (context : Resolved.EvalContext) (rows : List (List Value))
    (operand : Resolved.Expr)
    (cells : ∀ value ∈ rows.map (operand.eval context),
      value = .null ∨ ∃ number, value = .integer number)
    (fits : ∀ k,
      fitsInt64Range ((integerCells (rows.map (operand.eval context))).take k).sum = true) :
    (Resolved.Aggregate.sum operand).eval context rows =
      if integerCells (rows.map (operand.eval context)) = [] then .null
      else .integer (integerCells (rows.map (operand.eval context))).sum := by
  simp (disch := assumption) only [sql_simp, Option.getD_some]

/-- A09 for a ledger of integers: for every database and environment as in
{name}`sumCents_check` whose cents on the scan are NULL or integers, and such that no order of
the cents overflows ({name}`RangeExit.never`), the program {name}`query` of {name}`sumCents`, run
at the initial context, ends with the row of NULL when there is no integer cent, and otherwise
with the row of their exact sum. Proof sketch: {name}`sumCents_check` gives the sum over some
permutation of the scan; no order overflows
({name}`Resolved.Aggregate.sum_fails_describes`), so {name}`integer_sum_failure` gives that each
prefix sum fits, and {name}`integer_sum_value` gives the sum, which a permutation keeps. -/
theorem integer_cents (db : Database) (env : Env) {position index : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (column : columnPosition table.columns (name! "cents") = some index)
    (cells : ∀ value ∈ centsOf (scanOf db position table) index,
      value = .null ∨ ∃ number, value = .integer number)
    (never : sumOrderTest (centsOf (scanOf db position table) index) = some .never) :
    (query sumCents sumCents_one).check (fun result _ => result = .ok [[
      if integerCells (centsOf (scanOf db position table) index) = [] then .null
      else .integer (integerCells (centsOf (scanOf db position table) index)).sum]])
      (ExecutionContext.initial db env) := by
  have describes := Resolved.Aggregate.sum_fails_describes (Resolved.EvalContext.bound [])
    (.column index) _ _ never
  simp only [RangeExit.Describes] at describes
  refine Sql.check_mono (sumCents_check db env found column never)
    fun _ _ ⟨arranged, perm, result⟩ => ?_
  rw [result]
  have same : (centsOf arranged index).Perm (centsOf (scanOf db position table) index) :=
    perm.map _
  have arrangedCells : ∀ value ∈ centsOf arranged index,
      value = .null ∨ ∃ number, value = .integer number :=
    fun value member => cells value (same.subset member)
  have fits : ∀ k, fitsInt64Range ((integerCells (centsOf arranged index)).take k).sum = true := by
    intro k
    cases outside : fitsInt64Range ((integerCells (centsOf arranged index)).take k).sum with
    | true => rfl
    | false =>
      exact absurd ((integer_sum_failure _ arranged (.column index) arrangedCells).mpr
        ⟨k, outside⟩) (describes arranged perm)
  have integers : (integerCells (centsOf arranged index)).Perm
      (integerCells (centsOf (scanOf db position table) index)) := same.filterMap _
  have sums : ∀ {first second : List Int}, first.Perm second → first.sum = second.sum := by
    intro first second perm
    induction perm with
    | nil => rfl
    | cons _ _ same => simp [same]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ left right => rw [left, right]
  have empty : integerCells (centsOf arranged index) = [] ↔
      integerCells (centsOf (scanOf db position table) index) = [] := by
    constructor <;> intro none
    · rw [none] at integers; exact List.nil_perm.mp integers
    · rw [none] at integers; exact List.perm_nil.mp integers
  rw [integer_sum_value _ arranged (.column index) arrangedCells fits, sums integers]
  simp only [empty]

-- Two small rows: no order overflows, and the run ends with the row of 30.
example : (query sumCents sumCents_one).check (fun result _ => result = .ok [[.integer 30]])
    (ExecutionContext.initial smallLedger Env.default) := by
  have values : centsOf (scanOf smallLedger 0 (ledgerOf smallLedger)) 1 =
      [.integer 10, .integer 20] := by
    decide +kernel
  refine Sql.check_mono (integer_cents smallLedger Env.default (position := 0) (index := 1)
    (table := ledgerOf smallLedger) (by decide +kernel) (by decide +kernel) ?_
    (by decide +kernel)) fun _ _ result => by rw [result, values]; decide +kernel
  rw [values]
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp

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
  have failed := (sumOf_fails_iff [.null, .integer 10, .integer (-3)] (by simp)).2 outside
  have safe : (sumOf [.null, .integer 10, .integer (-3)]).sumValue.isNone = false := by
    decide +kernel
  simp [safe] at failed

#print axioms integer_sum_failure
#print axioms integer_sum_value
#print axioms integer_cents

end SelectSumCases
