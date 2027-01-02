module -- shake: keep-all

public import BelaySqliteDomain.Write.SequenceChanges
public import Belay.Sqlite.Model.Mutation.Writes.AutomaticKeys
public import Belay.Sqlite.Model.Query.Exec -- shake: keep

/-! The shared domain owns the pure write operations. -/
