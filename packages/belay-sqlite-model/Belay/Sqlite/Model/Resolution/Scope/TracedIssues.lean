module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Scope.ValueIssue
public import Belay.Sqlite.Model.Resolution.Scope.Values
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The issues of expressions inside a traced computation: a child expression moves below the node
of its parent, and an operand is taken as a condition. -/

namespace Belay.Sqlite.Model

/-- A value issue moves below a node with {name}`ValueIssue.under`. -/
instance : Traced.Underable ValueIssue := ⟨ValueIssue.under⟩

/-- A condition inside a traced computation: the resolved expression of an operand, whose issue is
at {lit}`path`, as {name}`condition` takes it. The occurrences of the operand move below the node
of the condition. -/
def Traced.condition (path : List Nat) (operand : Traced ValueIssue Operand) : Traced ValueIssue Resolved.Expr :=
  (operand.under path).map (·.1)

end Belay.Sqlite.Model
