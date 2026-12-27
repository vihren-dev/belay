import Belay.Sqlite.Exploration
import Belay.Sqlite.Claims.InteractionLaws
import Belay.Sqlite.Check.CheckedLiteral
import Belay.Sqlite.Check.Files
import Belay.Sqlite.Program.Display
import Belay.Sqlite.Program.Session
import Belay.Sqlite.Program.System
import Belay.Sqlite.Claims.SendSuccess
import Belay.Sqlite.Check.Explanation
import Belay.Sqlite.Tactics.SelectCatalog
import Belay.Sqlite.Claims.Exclusion
import Belay.Sqlite.Check.Command
import Belay.Sqlite.Check.DocBlock
import Belay.Sqlite.Claims.ScopedRows

/-! The SQLite surface. It reads SQL text while a Lean file elaborates, with the SQLite parser
library in the Lean process, and translates the parse tree to the model's statement syntax with
the source range of each node ({lit}`Belay.Sqlite.Translation` of the text package below the
surface, ADR 0016, D2, amended). -/
