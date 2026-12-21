module

public import Belay.Sqlite.Model.Mutation.Writes.RowCheckOrder
import Belay.Sqlite.Model.Mutation.Writes.TableFailure
import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Mutation.Writes.Upsert
import Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import Belay.Sqlite.Model.Mutation.Writes.RowUpdate
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! The failure of an INSERT, in the order in which SQLite meets it: the rows in VALUES order, and
for each row its checks before the next row. For an INSERT with {lit}`ON CONFLICT` clauses or
algorithms, the failure of the row at which the statement stops, along the branches of
{name}`Belay.Sqlite.Model.LiteralData.upsertRow`. Theorems tie each failure to the checks of the
write, so a write that fails a constraint has a failure. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- The rows of an INSERT that SQLite checks for constraints: those before the first row whose
rowid alias SQLite refuses ({name}`aliasMismatch`), or all rows when there is no such row. -/
def checkedPrefix (table : Table) (values : List (List Value)) : List (List Value) :=
  match values.findIdx? (aliasMismatch table.shape) with
  | some index => values.take index
  | none => values

/-- The failure of a plain INSERT of the rows: the first failure ({name}`firstFailure`) of the
table with the first rows inserted, for the fewest rows of {name}`checkedPrefix` that fail; and
when no such count fails, the first failure of the table with all checked rows inserted. -/
def insertFailure (keys : List UniqueKey) (table : Table) (values : List (List Value)) : Option TableFailure :=
  let checked := checkedPrefix table values
  ((List.range checked.length).findSome? fun count => firstFailure keys (inserted table (checked.take (count + 1)))).orElse
    fun _ => firstFailure keys (inserted table checked)

/-- The failure of one row of an INSERT with clauses or algorithms, along the branches of
{name}`upsertRow`:

* the row by itself ({name}`rowFailure`: NOT NULL, {lit}`STRICT` and CHECK in SQLite's order). As
  {name}`upsertRow` does, this checks the late types before the conflicts of the row; SQLite checks
  them after the rowid in a table without a CHECK constraint, so for a row that fails both the
  message names the type where SQLite names the rowid;
* with a clause {lit}`DO NOTHING` that handles the row, none;
* with a clause {lit}`DO UPDATE`, the first failure of the table with the updated row, for a write
  that runs the CHECK constraints that read an assigned column
  ({name}`firstFailureWith` of {name}`CatalogTable.updateRunsChecks`);
* otherwise the keys that are not REPLACE and on which the row conflicts, when there are some;
* otherwise the first failure of the table without the rows that REPLACE deletes, with the row. -/
def upsertRowFailure (context : Resolved.EvalContext) (keys : List UniqueKey) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (table : Table) (values : List Value) : Option TableFailure :=
  let proposed := proposedRow table values
  (rowFailure table.shape proposed).orElse fun _ =>
  match handlingClause keys clauses table proposed with
  | some (clause, existing) => match clause.action with
    | .nothing => none
    | .update assignments _ =>
      let changed := movedRowid table.shape.rowidAlias
        (assignFrom context table.shape.columns assignments (existing.values ++ proposed.values) existing)
      firstFailureWith (table.shape.updateRunsChecks (assignments.map (·.1))) keys (replaceRow table existing changed)
  | none => match (List.range keys.length).filter fun index =>
        algorithmAt policy.keys index != .replace && conflictsAt keys table proposed index with
    | [] => let kept := replaced keys policy.keys table proposed
      firstFailure keys { kept with rows := kept.rows ++ [proposed] }
    | failing@(_ :: _) => some (.keys failing)

end LiteralData
end Belay.Sqlite.Model
