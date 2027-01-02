module -- shake: keep-all

public import BelaySqliteDomain.Write.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Mutation.Writes.RowMutation
import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

/-! The shared domain owns the pure write operations. -/
