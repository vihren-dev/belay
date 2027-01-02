module -- shake: keep-all

public import BelaySqliteDomain.Write.RowMutation
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

/-! The shared domain owns the pure write operations. -/
