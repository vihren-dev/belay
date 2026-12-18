module

import all Belay.Sqlite.Model.Values.Core.ByteText
import all Belay.Sqlite.Model.Values.Core.Identifier
public import Belay.Sqlite.Model.Values.Core.ByteText
public import Belay.Sqlite.Model.Values.Core.Identifier

public section

set_option doc.verso true

/-! Laws for identifier equality. -/

namespace Belay.Sqlite.Model

/-- For every identifier, {name}`Identifier.sameName` returns true when both arguments are that
identifier. Proof sketch: the folded byte list equals itself. -/
@[simp] theorem Identifier.sameName_self (name : Identifier) : name.sameName name = true := by
  simp [Identifier.sameName]

/-- For any two identifiers, {name}`Identifier.sameName` compares their ASCII-folded bytes.
Proof sketch: this is the defining comparison. -/
theorem Identifier.sameName_eq (left right : Identifier) :
    left.sameName right = (left.folded == right.folded) := by rfl

/-- For every name that is the keyword {lit}`pragma_table_info` without ASCII case, the lowercase name starts with
{lit}`pragma_`, which is the test of {lit}`resolveReference` for a table-valued pragma. Proof sketch: the lowercase
name is the keyword ({name}`equalsKeyword`), which starts with {lit}`pragma_` by computation. -/
theorem Identifier.pragma_prefix_of_isKeyword (name : Identifier)
    (isFunction : name.isKeyword (bytes! "pragma_table_info") = true) :
    (bytes! "pragma_").isPrefixOf name.folded = true := by
  have folded : name.folded = bytes! "pragma_table_info" := by
    simpa [Identifier.isKeyword, equalsKeyword, Identifier.folded] using isFunction
  rw [folded]
  decide

/-- Comparison with an identifier built from text folds the ASCII bytes of both names.
Proof sketch: expand UTF-8 conversion and the fold used by identifier equality. -/
theorem Identifier.sameName_ofString (text : String) (name : Identifier) :
    (Identifier.ofString text).sameName name =
      (let fold := fun byte : UInt8 => if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte
       text.toUTF8.toList.map fold == name.bytes.map fold) := by rfl

/-- For every two names: the names are the same in one order exactly when they are the same in the other. Proof
sketch: the comparison is equality of the folded names, which is symmetric. -/
theorem Identifier.sameName_comm (left right : Identifier) : left.sameName right = right.sameName left := by
  unfold Identifier.sameName
  by_cases same : left.folded = right.folded
  · simp [same]
  · have different : ¬ right.folded = left.folded := fun h => same h.symm
    rw [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr different]

end Belay.Sqlite.Model
