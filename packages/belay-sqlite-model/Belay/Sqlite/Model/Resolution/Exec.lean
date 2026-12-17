module -- shake: keep-all

public import Belay.Sqlite.Model.Resolution.Scope.CommonTableErrors
public import Belay.Sqlite.Model.Resolution.Scope.NameResultSources
public import Belay.Sqlite.Model.Resolution.Scope.NameTraceConstraints
public import Belay.Sqlite.Model.Resolution.Scope.NameTraceSettled
public import Belay.Sqlite.Model.Resolution.Scope.NameTraceTypes
public import Belay.Sqlite.Model.Resolution.Scope.PrepareErrors
public import Belay.Sqlite.Model.Resolution.Scope.RestrictionText
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Scope
public import Belay.Sqlite.Model.Resolution.Scope.StatementPrepareError
public import Belay.Sqlite.Model.Resolution.Scope.ViewErrors
public import Belay.Sqlite.Model.Resolution.SourceKind

/-! These scopes and diagnostics let preparation record what each name denotes before a statement runs. -/
