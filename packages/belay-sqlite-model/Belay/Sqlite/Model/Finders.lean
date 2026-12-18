module -- shake: keep-all

public import Belay.Sqlite.Model.Certificates.FinderProposals
public import Belay.Sqlite.Model.Query.Finders.BlockFinder
public import Belay.Sqlite.Model.Query.Finders.ExpressionFinder

/-! The decoders and certificate finders for query blocks. Import this module to search for
a certificate. Each proposal must pass the executable certificate check. -/
