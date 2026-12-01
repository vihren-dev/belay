import Belay.Sqlite.Model.Certificates.Arrange
import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Certificates.CertaintyChain
import Belay.Sqlite.Model.Certificates.CertaintyParts
import Belay.Sqlite.Model.Certificates.Chain
import Belay.Sqlite.Model.Certificates.Check
import Belay.Sqlite.Model.Certificates.DistinctStep
import Belay.Sqlite.Model.Certificates.Each
import Belay.Sqlite.Model.Certificates.Once
import Belay.Sqlite.Model.Certificates.OrderTail
import Belay.Sqlite.Model.Certificates.OrderTailListing
import Belay.Sqlite.Model.Certificates.Pair
import Belay.Sqlite.Model.Certificates.RankWindowStep
import Belay.Sqlite.Model.Certificates.SameResults
import Belay.Sqlite.Model.Certificates.Search
import Belay.Sqlite.Model.Certificates.Step
import Belay.Sqlite.Model.Certificates.Through
import Belay.Sqlite.Model.Certificates.Transport
import Belay.Sqlite.Model.Certificates.WindowCertainty
import Belay.Sqlite.Model.Certificates.WindowStep

/-! The certificate module of the model without its finders: steps that choose, their
combinators with the law that connects each step with its meaning, and the Level 1 check with a
certificate. The root module {lit}`Belay.Sqlite.Model` imports it. The finders, which have no law,
are in the root {lit}`Belay.Sqlite.Model.Finders`. -/
