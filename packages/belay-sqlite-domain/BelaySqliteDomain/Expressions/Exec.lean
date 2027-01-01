module -- shake: keep-all

public import BelaySqliteDomain.Expressions.ExprEval
public import BelaySqliteDomain.Expressions.Operations

/-! Single-row evaluation accepts subquery results through a callback so it can run independently of query execution. -/
