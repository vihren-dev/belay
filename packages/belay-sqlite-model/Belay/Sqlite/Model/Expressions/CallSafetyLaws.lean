module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.Operations
public import Belay.Sqlite.Model.Values.Json.FunctionLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.Operations

public section

set_option doc.verso true

/-! The scalar evaluator succeeds on functions classified as safe. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every scalar function that cannot fail ({name}`ScalarFunction.canFail` is false) and
all argument values, {name}`ScalarFunction.apply` gives a value. Proof sketch: split on the
function, which leaves the functions that cannot fail, and on the case of
{name}`ScalarFunction.apply` for the argument list; each case of these functions is a value. -/
theorem ScalarFunction.apply_ok (function : ScalarFunction) (values : List Value)
    (safe : function.canFail = false) : ∃ value, function.apply values = .ok value := by
  have impossible := mt (ScalarFunction.canFail_iff function).mpr (by simp [safe])
  cases function <;> simp at impossible <;> unfold ScalarFunction.apply <;> split <;>
    first | exact ⟨_, rfl⟩ | simp_all

end Belay.Sqlite.Model.Resolved

/-! Laws for proving that a function call can return a value on one row. -/

namespace Belay.Sqlite.Model.Resolved.CallSafety

/-- A call succeeds on these arguments if it returns any SQL value, including NULL. -/
def Succeeds (call : α → Except ε Value) (args : α) := ∃ v, call args = .ok v

/-- If the arguments have fault {name}`Fault.none`, the call returns a value, and the classifier
gives {name}`Fault.none` to each successful result, the joined fault is {name}`Fault.none`.
Substitute the successful result and the fault of its arguments into the join. -/
theorem callFault {call : α → Except ε Value} {args : α} {fault : Fault}
    (classify : Except ε Value → Fault) (ok : ∀ v, classify (.ok v) = .none)
    (inputs : fault = .none) (safe : Succeeds call args) :
    fault.join (classify (call args)) = .none := by
  obtain ⟨v, h⟩ := safe
  rw [h, ok, inputs]; rfl

/-- If the scalar function differs from {name}`ScalarFunction.iif`, its arguments have fault
{name}`Fault.none`, and {name}`ScalarFunction.apply` succeeds on their values, the fault of
the {name}`Expr.scalar` expression on this row is {name}`Fault.none`.
Proof sketch: each eager constructor uses the same fault calculation in the evaluator. -/
theorem scalarFault {f : ScalarFunction} {args : Arguments} {c : EvalContext} {r : List Value}
    (strict : f ≠ .iif) (inputs : (args.evaluate c r).2 = .none)
    (call : Succeeds f.apply (args.eval c r)) :
    ((Expr.scalar f args).evaluate c r).2 = .none := by
  have law := callFault Fault.ofFunction (fun _ => rfl) inputs call
  cases f <;> first | contradiction | exact law

/-- If the arguments have fault {name}`Fault.none` and {name}`Json.apply` succeeds on their
values paired with their subtype flags, the fault of {name}`Expr.json` is {name}`Fault.none`.
Apply the common call law with the JSON fault classifier. -/
theorem jsonFault {f : JsonFunction} {args : Arguments} {c : EvalContext} {r : List Value}
    (inputs : (args.evaluate c r).2 = .none)
    (call : Succeeds (Json.apply f) ((args.eval c r).zip (args.givesJson c r))) :
    ((Expr.json f args).evaluate c r).2 = .none := by
  exact callFault Fault.ofJson (fun _ => rfl) inputs call

/-- For every SQL value, {name}`Except.ok` of that value is a successful result. The value
itself witnesses the existential. -/
theorem succeedsOk (v : Value) : ∃ w, (Except.ok v : Except ε Value) = .ok w := ⟨v, rfl⟩

/-- If both operands have fault {name}`Fault.none`, the comparison has fault {name}`Fault.none`. Rewrite both sides of the fault join. -/
theorem compareFault {op aff x y coll c r}
    (a : (Expr.evaluate c r x).2 = .none) (b : (Expr.evaluate c r y).2 = .none) :
    ((Expr.compare op aff x y coll).evaluate c r).2 = .none := by
  change Fault.join _ _ = _
  rw [a, b]; rfl

/-- If the head and tail have fault {name}`Fault.none`, the argument list has fault {name}`Fault.none`. Substitute their faults in the join. -/
theorem consFault {x xs c r} (a : (Expr.evaluate c r x).2 = .none)
    (b : (Arguments.evaluate c r xs).2 = .none) :
    ((Arguments.cons x xs).evaluate c r).2 = .none := by
  change Fault.join _ _ = _
  rw [a, b]; rfl

/-- A fault-free expression passes the row check for a WHERE clause. Reduce the singleton
filter check and substitute the fault. -/
theorem filterSafe {e : Expr} {c r} (safe : (e.evaluate c r).2 = .none) :
    (some e).toList.any (·.mayFailOn c r) = false := by
  change (_ != Fault.none || false) = false
  rw [safe]; rfl

/-- If the arguments have fault {name}`Fault.none`, the date call has fault {name}`Fault.none`.
The evaluator returns the argument fault directly. -/
theorem dateFault {f args c r} (safe : (Arguments.evaluate c r args).2 = .none) :
    ((Expr.date f args).evaluate c r).2 = .none := safe

/-- An IIF call is safe when the condition and the tail are safe. Substitute both faults in the
evaluator's join, which softens the fault of the tail. -/
theorem iifFault {head tail c r} (a : (Expr.evaluate c r head).2 = .none)
    (b : (Arguments.evaluate c r tail).2 = .none) :
    ((Expr.scalar .iif (.cons head tail)).evaluate c r).2 = .none := by
  change Fault.join _ (Fault.soften _) = _
  rw [a, b]; rfl

/-- For every JSON function and list of arguments that satisfy {name}`JsonInputs`,
{name}`Json.apply` returns a SQL value. Proof sketch: use the
value returned by {name}`json_returns` as the witness of success. -/
theorem jsonSucceeds {f : JsonFunction} {args : List (Value × Bool)} (safe : JsonInputs f args) :
    Succeeds (Json.apply f) args := by
  exact json_returns safe

/-! Input conditions for SQLite scalar calls in any expression. -/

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
