import Belay.Sqlite.Model.Execution
import Belay.Sqlite.Model.Mutation
import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Resolution
import Belay.Sqlite.Model.Expressions
import Belay.Sqlite.Model.Catalog
import Belay.Sqlite.Model.Forms
import Belay.Sqlite.Model.Values
import Belay.Sqlite.Model.Schema.Rows.ExecutionMessages

import Belay.Sqlite.Model.Bags
import Belay.Sqlite.Model.Certificates

/-! SQLite states, the facts of an admitted and of a valid database, the theorems of the statements
that keep the unique keys, supported execution, the output of each statement and the results that
SQLite may give for it, the laws of the check pragmas and of {lit}`foreign_key_check`, a run of
statement syntax that continues after an error, the constraints that a failed write names,
structural preservation facts, the effect of a plain INSERT and of a SELECT step, the bound of a
unique lookup in a partial index, and name resolution from statement syntax to resolved statements
with its specification and laws, the success of the derived-column migration, the form checks of
expressions and one-table reads, query results as bags and ranked bags with the enumerations of
their choices ({lit}`Belay.Sqlite.Model.Bags`), steps that choose, with their combinators and the
check with a certificate ({lit}`Belay.Sqlite.Model.Certificates`), and the steps of a query
({lit}`Belay.Sqlite.Model.Query`). The finders, which have no law, are not imported here;
a search for a certificate imports {lit}`Belay.Sqlite.Model.Finders`. -/
