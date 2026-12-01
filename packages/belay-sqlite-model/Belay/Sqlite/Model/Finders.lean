import Belay.Sqlite.Model.Certificates.Finder
import Belay.Sqlite.Model.Certificates.FinderCombinators
import Belay.Sqlite.Model.Queries.Steps.Finders.CallDecoders
import Belay.Sqlite.Model.Queries.Steps.Finders.GroupFinder
import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinder

/-! The finders of the model: the generic finders of the steps that choose and their combinators,
the decoders of the text aggregates, and the finders of a query block. A finder proposes
certificates and has no law: the Level 1 check checks each certificate that it proposes. Import
this root to search for a certificate. The root module {lit}`Belay.Sqlite.Model` does not import
it, so no law of the model or of a package that imports the model can depend on a finder. -/
