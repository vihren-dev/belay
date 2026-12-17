module

public import Belay.Sqlite.Model.Forms.SyntaxEquality
import all Belay.Sqlite.Model.Forms.SyntaxEquality

public section

set_option doc.verso true

/-! The structural comparison of SQL expressions is reflexive. -/

namespace Belay.Sqlite.Model

/-- For every expression, it is the same as itself ({name}`Syntax.Expr.same`). Proof sketch:
induction over the expression and its lists; each constructor compares equal parts. -/
theorem Syntax.Expr.same_self (a : Syntax.Expr) : a.same a = true := by
  induction a using Syntax.Expr.rec (motive_2 := fun xs => Syntax.Expr.sameList xs xs = true)
    (motive_3 := fun x => x.all (fun e => e.same e) = true)
  all_goals first
    | simp_all [Syntax.Expr.same, Syntax.Expr.sameList]
    | (rename_i message _; cases message <;> simp_all [Syntax.Expr.same])

end Belay.Sqlite.Model
