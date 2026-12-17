module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Equality of expressions as written, by structural recursion, so that the kernel reduces it
in the proofs of conformance cases. The derived {lit}`BEq` of {lit}`Syntax.Expr`, a nested
inductive type, is not structural, and the kernel cannot reduce it. Resolution compares the
aggregate calls of a query with it (ADR 0018, D3). -/

namespace Belay.Sqlite.Model

/-- The index of the first expression of the list that is the same as the given one
({name}`Syntax.Expr.same`), if any. -/
def Syntax.Expr.indexIn (expression : Syntax.Expr) (list : List Syntax.Expr) : Option Nat :=
  list.findIdx? (·.same expression)

/-- The expressions of the list without the later copies of an expression
({name}`Syntax.Expr.same`), in order. -/
def Syntax.Expr.distinctList (list : List Syntax.Expr) : List Syntax.Expr :=
  list.foldl (fun kept expression => if kept.any (·.same expression) then kept else kept ++ [expression]) []

end Belay.Sqlite.Model
