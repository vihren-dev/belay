module

import Belay.Sqlite.Model.Values.Core.ScalarFunctionLaws
import Belay.Sqlite.Model.Values.Scalar.CallInputLaws
import all Belay.Sqlite.Model.Expressions.CallSafetyLaws
import all Belay.Sqlite.Model.Expressions.Scalar
import all Belay.Sqlite.Model.Expressions.ScalarLaws
public import Belay.Sqlite.Model.Expressions.CallSafetyLaws
public import Belay.Sqlite.Model.Expressions.Scalar

public section

set_option doc.verso true

/-! Input conditions for SQLite scalar calls in any expression. -/

namespace Belay.Sqlite.Model.Resolved.CallSafety

/-- An escape passes the LIKE check if its text, when present, has one UTF-8 leading byte. -/
def ValidEscape (v : Value) : Prop :=
  ∀ bytes, cText? v = some bytes → (bytes.filter fun byte => byte &&& 0xC0 != 0x80).length = 1

/-- Input conditions for calls of {name}`ScalarFunction.apply`:
* ABS with one argument excludes the integer −9223372036854775808.
* Zeroblob with one argument converts it to an integer, replaces a negative size with
  zero, and requires the size to be at most {name}`zeroblobLimit`.
* LIKE and GLOB with two arguments require the pattern's text bytes to fit
  {name}`likePatternLimit`. Three-argument LIKE also requires {name}`ValidEscape` on its escape.
* UNISTR with one argument requires the escape decoder to return a value.
* For a nonempty printf call, whenever the format has text bytes, the format interpreter
  must return output bytes for that format and the remaining arguments.
* All other function and arity combinations require no evidence. This includes total
  functions and the evaluator's NULL defaults for arities the resolver would reject. -/
def ScalarInputs : ScalarFunction → List Value → Prop
  | .abs, [v] => v ≠ .integer (-(2^63))
  | .zeroblob, [v] => ¬ zeroblobLimit < (if v.toInt64 < 0 then 0 else v.toInt64)
  | .like, [p, _] | .glob, [p, _] => ¬ likePatternLimit < p.textBytes.length
  | .like, [p, _, esc] => (¬ likePatternLimit < p.textBytes.length) ∧ ValidEscape esc
  | .unistr, [v] => ∃ out, unistrValue v = some out
  | .printf, fmt :: rest =>
    ∀ bytes, cText? fmt = some bytes → ∃ out, printfFrom bytes.toArray (bytes.length + 1) 0 rest = .ok out
  | _, _ => True

/-- A pattern within the size limit returns a value when each supplied escape satisfies
{name}`ValidEscape`. Split on the optional escape and its text, then substitute its length. -/
private theorem pattern_ok (dialect : PatternDialect) (p s : Value) (escape : Option Value)
    (size : ¬ likePatternLimit < p.textBytes.length)
    (valid : ∀ v ∈ escape, ValidEscape v) :
    ∃ value, likeResult dialect p s escape = .ok value := by
  exact likeResult_ok dialect p s escape size valid

/-- ABS can return a value when its argument differs from the smallest signed integer.
Proof sketch: inspect the storage class and exclude the overflowing integer. -/
theorem absSucceeds (v : Value) (safe : v ≠ .integer (-(2^63))) :
    Succeeds ScalarFunction.abs.apply [v] := by
  cases v <;> try exact ⟨_, rfl⟩
  rename_i n
  have bound : n ≠ -9223372036854775808 := fun eq => safe (congrArg Value.integer eq)
  simp [Succeeds, ScalarFunction.apply, bound]

/-- A zeroblob of the requested nonnegative size succeeds within the model limit.
Rewrite the evaluator's size check with the supplied bound. -/
theorem zeroblobSucceeds (v : Value)
    (fits : ¬ zeroblobLimit < (if v.toInt64 < 0 then 0 else v.toInt64)) :
    Succeeds ScalarFunction.zeroblob.apply [v] := by
  simp [Succeeds, ScalarFunction.apply, fits]

/-- If decoding the Unicode escapes gives a value, UNISTR returns that value.
Substitute the decoder's result in the scalar evaluator. -/
private theorem unistr_ok (v : Value) (h : ∃ out, unistrValue v = some out) :
    Succeeds ScalarFunction.unistr.apply [v] := by
  obtain ⟨out, ok⟩ := h
  exact ⟨out, by simp [ScalarFunction.apply, ok]⟩

/-- If the format interpreter succeeds on the bytes of the format, printf returns a value.
A NULL format returns NULL directly. Otherwise map the successful bytes to SQL text. -/
private theorem printf_ok (fmt : Value) (rest : List Value) (h : ScalarInputs .printf (fmt :: rest)) :
    Succeeds ScalarFunction.printf.apply (fmt :: rest) := by
  exact printfValue_ok fmt rest h

/-- If the inputs satisfy {name}`ScalarInputs`, the scalar evaluator returns a SQL value.
Use {name}`ScalarFunction.apply_ok` for total functions. For the six partial functions,
split on arity and use the input condition at the evaluator's error branch. -/
theorem scalarSucceeds {f : ScalarFunction} {args : List Value} (safe : ScalarInputs f args) :
    Succeeds f.apply args := by
  by_cases total : f.canFail = false
  · exact f.apply_ok args total
  have partialCall := (ScalarFunction.canFail_iff f).mp (by simpa using total)
  rcases partialCall with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases args with
    | nil => first | exact ⟨_, rfl⟩ | exact ⟨_, printfValue_nil⟩
    | cons a tail =>
      first
      | exact printf_ok a tail safe
      | cases tail with
        | nil => first | exact ⟨_, rfl⟩ | exact absSucceeds _ safe | exact zeroblobSucceeds _ safe | exact unistr_ok _ safe
        | cons b tail =>
          cases tail with
          | nil => first | exact ⟨_, rfl⟩ | exact pattern_ok _ a b none safe (by simp)
          | cons e tail =>
            cases tail with
            | nil => first | exact ⟨_, rfl⟩ | exact pattern_ok _ a b (some e) safe.1 (by simpa using safe.2)
            | cons => exact ⟨_, rfl⟩

end Belay.Sqlite.Model.Resolved.CallSafety
