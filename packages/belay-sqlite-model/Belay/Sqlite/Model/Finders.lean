import Belay.Sqlite.Model.Certificates.FinderProposals
import Belay.Sqlite.Model.Queries.Steps.Finders.CallDecoders
import Belay.Sqlite.Model.Queries.Steps.Finders.GroupFinder
import Belay.Sqlite.Model.Queries.Steps.Finders.TieFinder
import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinder

/-! The decoders and certificate finders for query blocks. Import this module to search for
a certificate. Each proposal must pass the executable certificate check. -/
