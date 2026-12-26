import Belay.Sqlite.Program.DatabaseDiagnostics

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- The state before a statement and the name decisions of its preparation.
Catalog positions in the trace belong to the schema of each source. -/
structure StatementContext where
  /-- All catalogs visible to the statement. -/
  catalogs : Schemas Catalog
  /-- Rows by schema and catalog position. Omit them after an unevaluated write. -/
  rows? : Option (Schemas (List (List Row)))
  /-- Decisions up to and including a failed lookup. -/
  trace : NameTrace
  /-- Whether this statement changes the identity of a MAIN table. -/
  changesMain : Bool := false

open Belay.Sqlite.Model Translation

/-- Whether the statement can change the stored rows of a table, or the catalog positions that
index them, so that rows known before it are not known after it. Every statement that writes, and
every statement that creates, drops or alters a catalog object, counts.
For example, CREATE TABLE AS SELECT populates a new table and a dropped view or index
moves the positions of the objects after it. Only a query, a transaction statement and a pragma
leave the rows as they were; a later {lit}`ROLLBACK` follows the write that it undoes. -/
def mayChangeRows : Syntax.Statement → Bool
  | .select .. | .begin _ | .commit | .rollback | .pragma .. => false
  | .insert .. | .insertSelect .. | .update .. | .delete .. | .dropTable .. | .createTable .. | .createTableAs .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn ..
  | .createView .. | .createIndex .. | .dropView .. | .dropIndex .. | .createTrigger ..
  | .dropTrigger .. => true

/-- CREATE TABLE with explicit columns or a query can introduce a MAIN origin.
Compare catalogs on relevant DDL to exclude failures and conditional no-ops. -/
private def changesMainTable (statement : Syntax.Statement) (before after : SchemaConnection) : Bool :=
  match statement with
  | .createTable .. | .createTableAs .. | .dropTable .. | .renameTable .. =>
    before.state.database.main.catalog != after.state.database.main.catalog
  | .rollback => before.state.snapshot.isSome
  | .createIndex .. | .createView .. | .createTrigger .. | .dropIndex .. | .dropView ..
  | .dropTrigger .. | .addColumn .. | .renameColumn .. | .dropColumn ..
  | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma ..
  | .begin _ | .commit => false

/-- Prepare each statement once to obtain both the trace and the plan.
Execute the plan for a running script and predict catalog changes otherwise.
A restriction still supplies the trace of the final statement. -/
private def sessionContexts (connection : SchemaConnection) (execute known : Bool) (index : Nat) :
    List (Located Syntax.Statement) → List StatementContext × List Output
  | [] => ([], [])
  | item :: rest =>
    let (result, trace) := connection.prepareTraced runContext item.value
    let db := connection.state.database
    let here : StatementContext :=
      { catalogs := db.map Model.Database.catalog, trace,
        rows? := if known then some (db.map Model.Database.rows) else none }
    let step : Option (SchemaConnection × List Output) := do
      let plan ← result.toOption
      if execute then
        let first ← (plan.execute connection runContext.profile none index []).toOption.bind List.head?
        return (first.next, [first.output])
      else
        return ((← predictedSession connection plan), [])
    match step with
    | none => ([here], [])
    | some (next, outputs) =>
      let later := sessionContexts next execute (known && (execute || !mayChangeRows item.value)) (index + 1) rest
      ({ here with changesMain := changesMainTable item.value connection next } :: later.1, outputs ++ later.2)

/-- The contexts for a script that only prepares statements. Rows stay
known up to the first possible write. -/
def resolvedContexts (state : ResolveState) (rows? : Option (List (List Row)))
    (items : List (Located Syntax.Statement)) : List StatementContext :=
  (sessionContexts (preparationSession state (rows?.getD [])) false rows?.isSome 0 items).1

/-- The contexts and outputs of a running script, using the first permitted
execution of each statement. Row counts include changes to TEMP. -/
def executedContexts (index : Nat) (connection : Connection)
    (items : List (Located Syntax.Statement)) : List StatementContext × List Output :=
  sessionContexts (editorSession connection) true true index items

end Belay.Sqlite
