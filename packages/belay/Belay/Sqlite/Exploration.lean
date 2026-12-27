import Belay.Sqlite.Exploration.StatementLaws
import Belay.Sqlite.Exploration.Statement
import Belay.Sqlite.Exploration.InspectionLaws
import Belay.Sqlite.Exploration.Inspection
import Belay.Sqlite.Exploration.State

/-! One public import for immutable SQLite exploration. Start with one
or several possible systems, inspect connections and check statements.
The accompanying laws relate each check to compatible histories. -/
