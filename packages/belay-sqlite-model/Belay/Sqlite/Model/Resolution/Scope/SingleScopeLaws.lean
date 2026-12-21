module

import all Belay.Sqlite.Model.Resolution.Scope.NameBoundsLaws
import all Belay.Sqlite.Model.Resolution.Scope.Scope
public import Belay.Sqlite.Model.Resolution.Scope.NameBoundsLaws

public section

set_option doc.verso true

/-! A single table fits the width of its columns. -/

namespace Belay.Sqlite.Model

/-- For every name, columns and rowid flag, the scope of one table ends below the number of its columns ({name}`Scope.Bounded`). Proof sketch: the only source has offset zero.  -/
theorem Scope.single_bounded (name : Identifier) (columns : List CatalogColumn) (hasRowid : Bool) :
    (Scope.single name columns hasRowid).Bounded columns.length := by
  intro source member
  simp only [Scope.single, List.mem_singleton] at member
  subst member
  simp

end Belay.Sqlite.Model
