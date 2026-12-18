module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
public import Lean.Expr
public import Lean.Level
public import Lean.ToExpr

public section

set_option doc.verso true

/-! The codec builds kernel terms for resolved JSON function names.
Keeping the encoder here lets the core model avoid the Lean compiler API. -/

namespace Belay.Sqlite.Model

deriving instance Lean.ToExpr for Resolved.JsonFunction

end Belay.Sqlite.Model
