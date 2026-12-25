import Belay.Sqlite.Syntax.Literals
import Belay.Sqlite.Program.Script

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model Translation

/-- The prepare error at the name of its message in the statement ({name}`PrepareError.name?`,
{name}`nameRange?`), or at the statement; the message is SQLite's
({name}`PrepareError.message`). -/
def prepareDiagnostic (bytes : ByteArray) (item : Located Syntax.Statement) (error : PrepareError) :
    Diagnostic :=
  let (start, stop) := (error.name?.bind (nameRange? bytes item.span)).getD (statementRange item)
  { start, stop, message := error.message }

/-- The restriction at the node that its path selects in the statement ({name}`Span.select`),
with the model's reason ({name}`NodeRestriction.reason`): SQLite runs such SQL, so it gives no
message. -/
def restrictionDiagnostic (item : Located Syntax.Statement) (restriction : NodeRestriction) :
    Diagnostic :=
  let (start, stop) := item.span.select restriction.path
  { start, stop, message := restriction.reason }

/-- The editor starts a script with its supplied MAIN, an empty TEMP and
the settings and counters of its connection. -/
def editorSession (connection : Connection) : SchemaConnection :=
  let pair := fun (db : Model.Database) => Schemas.pair db ({} : Model.Database)
  { state := { database := pair connection.state.database, snapshot := connection.state.snapshot.map pair,
               clock := connection.state.clock, counters := connection.state.counters },
    foreignKeys := connection.foreignKeys, recursiveTriggers := connection.recursiveTriggers }

/-- A script that only prepares statements needs the starting catalog and settings.
Supply the MAIN rows for hovers when they are known. -/
def preparationSession (state : ResolveState) (rows : List (List Row) := []) : SchemaConnection :=
  editorSession { state := { database := { catalog := state.catalog, rows },
                              snapshot := state.saved.map fun catalog => { catalog } },
                  foreignKeys := state.foreignKeys, recursiveTriggers := state.recursiveTriggers }

/-- Predict the catalogs after successful execution without evaluating statements.
The planner supplies the local catalog. Publication applies transaction control to
both schemas. Rows after a possible write are unknown to the editor. -/
def predictedSession (connection : SchemaConnection) (plan : SchemaPlan) : Option SchemaConnection := do
  let target ← connection.focus plan.slot
  let after := plan.after
  let staged ← connection.publish plan
    { state := { target.state with
        database := { target.state.database with catalog := after.catalog }
        snapshot := after.saved.map fun catalog => { catalog } },
      foreignKeys := after.foreignKeys, recursiveTriggers := after.recursiveTriggers }
  let edited ← staged.installPrivate runContext.profile plan.privateEdit
  let rollback := connection.state.snapshot.isSome && staged.state.snapshot.isNone && !plan.statement.commits
  return edited.rebind connection.state.database plan.slot plan.bindings plan.statement
    (!(plan.statement matches .prepareError _)) rollback

/-- Prepare the script in order. A prepare error leaves both catalogs
unchanged. A restriction ends the traversal at its exact syntax path. -/
private def sessionDiagnostics (connection : SchemaConnection) (bytes : ByteArray) :
    List (Located Syntax.Statement) → List Diagnostic
  | [] => []
  | item :: rest => match (connection.prepareTraced runContext item.value).1 with
    | .error restriction => [restrictionDiagnostic item restriction]
    | .ok plan =>
      let diagnostics := (plan.statement.prepareError?.map (prepareDiagnostic bytes item)).toList
      match predictedSession connection plan with
      | none => diagnostics
      | some next => diagnostics ++ sessionDiagnostics next bytes rest

/-- Errors of a script that starts with the supplied MAIN catalog and an empty TEMP.
For example, {lit}`SELECT nmae FROM t` against {lit}`t(a)` highlights bytes 7 to 11. -/
def scriptDiagnostics (state : ResolveState) (bytes : ByteArray) (items : List (Located Syntax.Statement)) :
    List Diagnostic :=
  sessionDiagnostics (preparationSession state) bytes items

end Belay.Sqlite
