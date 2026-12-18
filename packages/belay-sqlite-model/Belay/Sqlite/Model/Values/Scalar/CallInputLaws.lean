module

public import Belay.Sqlite.Model.Values.Scalar.Arithmetic
public import Belay.Sqlite.Model.Values.Scalar.Scalar
public import Belay.Sqlite.Model.Values.Scalar.Functions.Printf
import all Belay.Sqlite.Model.Values.Scalar.Scalar
import all Belay.Sqlite.Model.Values.Scalar.Functions.Printf

public section

set_option doc.verso true

/-! Sufficient conditions for LIKE, GLOB and formatted text to return SQL values. -/

namespace Belay.Sqlite.Model.Resolved.CallSafety

/-- A pattern within the size limit returns a value when each supplied escape satisfies
the one-character rule. Split on the optional escape and its text, then substitute its length. -/
theorem likeResult_ok (dialect : PatternDialect) (p s : Value) (escape : Option Value)
    (size : ¬ likePatternLimit < p.textBytes.length)
    (valid : ∀ v ∈ escape, ∀ bytes, cText? v = some bytes →
      (bytes.filter fun byte => byte &&& 0xC0 != 0x80).length = 1) :
    ∃ value, likeResult dialect p s escape = .ok value := by
  unfold likeResult
  simp only [size, ↓reduceIte]
  cases escape with
  | none => exact ⟨_, rfl⟩
  | some v =>
    cases h : cText? v with
    | none => simp [h, Except.map]
    | some bytes =>
      simp [h, valid v rfl bytes h, Except.map]

/-- For every format and list of arguments, if the formatter succeeds on
the text bytes of the format whenever present, printf returns a SQL value.
Proof sketch: NULL gives NULL. Otherwise map the formatted bytes to TEXT. -/
theorem printfValue_ok (fmt : Value) (rest : List Value)
    (h : ∀ bytes, cText? fmt = some bytes →
      ∃ out, printfFrom bytes.toArray (bytes.length + 1) 0 rest = .ok out) :
    ∃ value, printfValue (fmt :: rest) = .ok value := by
  cases eq : cText? fmt with
  | none => exact ⟨.null, by simp [printfValue, eq]⟩
  | some bytes =>
    obtain ⟨out, ok⟩ := h bytes eq
    exact ⟨.text out, by simp [printfValue, eq, ok, Except.map]⟩

/-- {name}`printfValue` returns NULL with no arguments. Proof sketch: compute the empty case. -/
theorem printfValue_nil : printfValue [] = .ok .null := by rfl

end Belay.Sqlite.Model.Resolved.CallSafety
