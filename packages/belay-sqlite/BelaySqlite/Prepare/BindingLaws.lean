module

public import BelaySqlite.Prepare.Bindings
import BelaySqliteDomain
import all BelaySqlite.Prepare.Bindings

public section

set_option doc.verso true

/-! Clients that bind parameters can use these laws to check slot widths,
cell limits and the conditions under which preparation accepts their inputs. -/

namespace BelaySqlite
open Belay.Sqlite.Model

/-- For any two numbers, a SELECT projecting the first parameter with a LIMIT
from the second has width equal to their maximum, even for repeated or sparse
slots. If either is zero, {name}`parameterWidth` rejects the shape.

Proof sketch: unfold the two written operands and discard the zero widths
of all empty clauses. -/
theorem parameterWidth_select_limit (i j : Nat) :
    parameterWidth (.select [.expression (.parameter i) none {}] none [] none [] []
      (some (.parameter j)) none) =
      if i = 0 ∨ j = 0 then none else some (max i j) := by
  cases i <;> cases j <;>
    simp [parameterWidth, bodyWidth, queryWidth, widths, resultWidth, exprWidth, exprWidths,
      combine, List.reduceOption]

/-- For any limits and supplied cell, {name}`bindingSupported` accepts exactly
signed 64-bit integers, text and blobs within the byte limit, and all NULL and
REAL cells. Proof sketch: unfold the storage bound of each class. -/
theorem bindingSupported_iff (limits : Limits) (v : Value) :
    bindingSupported limits v = true ↔
      match v with
      | .null | .real _ => True
      | .integer i => int64Minimum ≤ i ∧ i ≤ int64Maximum
      | .text bytes | .blob bytes => bytes.length ≤ limits.length := by
  cases v <;> simp [bindingSupported, fitsInt64Range_iff]

/-- For every profile, slot shape and input list, {name}`checkBindings` returns the
specified output exactly when the output equals the input, the shape has a width
within the profile, the input fits that width, and every supplied cell passes
{name}`bindingSupported`. There is no lower bound on the number of supplied cells.

Proof sketch: split first on the shape, then on each rejection condition.
Expand the list check to a condition on every member. -/
theorem checkBindings_ok_iff (p : Profile) (shape : Option Nat) (input output : List Value) :
    checkBindings p shape input = .ok output ↔
      input = output ∧
      (∃ n, shape = some n ∧ n ≤ p.limits.variableNumber ∧ input.length ≤ n) ∧
      ∀ v ∈ input, bindingSupported p.limits v = true := by
  cases shape with
  | none => simp [checkBindings]
  | some n =>
    by_cases tooWide : n > p.limits.variableNumber
    · simp [checkBindings, tooWide, Nat.not_le.mpr tooWide]
    by_cases surplus : input.length > n
    · simp [checkBindings, tooWide, surplus, Nat.not_le.mpr surplus]
    by_cases supported : input.all (bindingSupported p.limits) = true
    · simp [checkBindings, tooWide, surplus, supported, Nat.le_of_not_gt tooWide,
        Nat.le_of_not_gt surplus, ← List.all_eq_true]
    · simp [checkBindings, tooWide, surplus, supported, ← List.all_eq_true]

end BelaySqlite
