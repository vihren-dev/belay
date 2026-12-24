import Belay.Sqlite.Frontend.Grammar.Mappers

set_option doc.verso true

/-! CREATE VIEW uses the existing query translator and indexed subquery list.
The model retains this syntax until a statement uses the view. SQLite names an unaliased
column of a view by its text and a rename rewrites that text, so the body records the name tokens
of its result columns ({lit}`recordingNameTokens`). -/

namespace Belay.Sqlite.Translation

open Belay.Sqlite.Model

/-- Translate CREATE VIEW, including IF NOT EXISTS and optional output names.
Keep the TEMP keyword and schema name separate for resolution. -/
def createView (tree : SqlTree) (command : ParseNode) : TranslateM (Located Syntax.Statement) := do
  let parts ← require tree command ["createkw", "temp", "VIEW", "ifnotexists", "nm", "dbnm", "eidlist_opt",
    "AS", "select"]
  let temporary := temporaryKeyword tree parts[1]!
  let (name, schema) ← nameWithSchema tree parts[4]! parts[5]!
  let columns ← queryColumnNames tree parts[6]!
  let body := parts[8]!
  let (clauses, items) ← recordingNameTokens (statementSubqueries (queryClauses tree body))
  let query := clauses.subquery (missing body.start body.stop) body.start body.stop
  let subqueries := sequence items body.start body.stop
  return composite (.createView name.value (!parts[3]!.children.isEmpty) columns.value query.value subqueries.value
      schema.value temporary.value) command.start command.stop
    #[name.span, spanOf parts[3]!, columns.span, query.span, subqueries.span, schema.span, temporary.span]

end Belay.Sqlite.Translation
