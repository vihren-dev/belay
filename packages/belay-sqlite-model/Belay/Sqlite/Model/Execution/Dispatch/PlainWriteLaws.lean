module

public import Belay.Sqlite.Model.Execution.Dispatch.InsertFrameLaws
public import Belay.Sqlite.Model.Execution.Dispatch.WriteStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Catalog

public section

set_option doc.verso true

/-! Transport ordinary UPDATE and DELETE through unrelated row changes.
These statements have no trigger or foreign-key rules. -/

namespace Belay.Sqlite.Model

/-- For every transformation of a database preserving its catalog
and target lookup and commuting with setting arbitrary target rows,
take two scan frames agreeing on all nested query sources without
initial images. For any rule-free UPDATE, clock, counters, parameters,
initial images and companion images, {name}`runStatement` on the
transformed target and second frame equals {name}`StatementRun.mapTarget`
of the run on the original target and first frame. This includes
RETURNING expressions, missing targets, unsupported runs, datatype
mismatches and constraint errors. No conclusion follows for failed
premises or for statements with write rules.

Proof sketch: agreement fixes the statement context. Identical
keys, assignment values and filter decisions give equal checks
and counts. Only successful checks store the updated rows. -/
theorem runStatement_update_mapTarget (f : Database → Database) (db : Database) (target : Nat)
    (catalog : (f db).catalog = db.catalog)
    (same : (f db).table target = db.table target)
    (set : ∀ rows, (f db).setRows target rows = f (db.setRows target rows))
    (clock : Int) (counts : Counters) (params : List Value)
    (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subs : List Resolved.Query) (a b : Database)
    (reads : ∀ q ∈ subs, Resolved.Query.Agrees b a none none q)
    (initial prior : Option Database) (images others : Option (Schemas Database)) :
    let stmt := Resolved.Statement.update target assignments filter returning subs none
    runStatement clock counts params stmt (f db) prior b others =
      (runStatement clock counts params stmt db initial a images).mapTarget f := by
  simp only [runStatement, same, Database.keys_eq, catalog,
    Resolved.statementContext_agrees clock counts params b a subs none none reads,
    updateOutcome, checkedWrite, set, Option.map_none, StatementRun.withKeys]
  split <;> repeat' first | rfl | split

/-- For every database transformation preserving the target lookup
and commuting with setting arbitrary rows there, take two scan frames
agreeing on every nested query source without initial images.
For any rule-free DELETE, clock, counters, parameters, initial images
and companion images, {name}`runStatement` on the transformed database
and second frame equals {name}`StatementRun.mapTarget` on the original
database and first frame. The statement may include RETURNING or
fail readiness. No catalog equality is required. Failed premises
or write rules give no guarantee.

Proof sketch: the same context and target table determine the
deleted rows and change count. The missing-table error keeps the
transformed input, and setting rows commutes in the success case. -/
theorem runStatement_delete_mapTarget (f : Database → Database) (db : Database) (target : Nat)
    (same : (f db).table target = db.table target)
    (set : ∀ rows, (f db).setRows target rows = f (db.setRows target rows))
    (clock : Int) (counts : Counters) (params : List Value) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subs : List Resolved.Query) (a b : Database)
    (reads : ∀ q ∈ subs, Resolved.Query.Agrees b a none none q)
    (initial prior : Option Database) (images others : Option (Schemas Database)) :
    let stmt := Resolved.Statement.delete target filter returning subs none
    runStatement clock counts params stmt (f db) prior b others =
      (runStatement clock counts params stmt db initial a images).mapTarget f := by
  simp only [runStatement, same, Resolved.statementContext_agrees clock counts params b a subs none none reads,
    set, Option.map_none, StatementRun.withKeys]
  split <;> rfl

open LayoutAssignment

/-- For any installation missing the target catalog object whenever
present, suppose the second state has the installed database and the
same counters as the first. Assume the scan frames agree on nested
query sources without initial images. Then for any rule-free UPDATE,
clock, parameters and initial and companion images, the second
{name}`SqlState.statementRun` is the first run with the installation
applied via {name}`StatementRun.mapTarget`. Unknown counters do not
invalidate the equality. No claim follows for failed premises.

Proof sketch: installation preserves the catalog. The missed target
gives lookup and row replacement agreement. Apply
{name}`runStatement_update_mapTarget` under the common counter gate. -/
theorem SqlState.statementRun_update_install (f : Lookup) (i : RowImage)
    (s t : SqlState) (target : Nat)
    (miss : ∀ obj, s.database.catalog[target]? = some obj → f i obj.name = none)
    (db : t.database = LayoutAssignment.database f i s.database)
    (counts : t.counters = s.counters)
    (clock : Int) (params : List Value)
    (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subs : List Resolved.Query) (a b : Database)
    (reads : ∀ q ∈ subs, Resolved.Query.Agrees b a none none q)
    (initial prior : Option Database) (images others : Option (Schemas Database)) :
    let stmt := Resolved.Statement.update target assignments filter returning subs none
    SqlState.statementRun t clock params stmt prior b others =
      (SqlState.statementRun s clock params stmt initial a images).mapTarget (LayoutAssignment.database f i) := by
  simp only [statementRun, counts]
  rw [db, runStatement_update_mapTarget (LayoutAssignment.database f i) s.database target rfl
    (database_table_at miss) (database_setRows miss) clock _ params assignments filter returning subs
    a b reads initial prior images others]
  rfl

/-- For any installation missing the target catalog object whenever
present, suppose the second state has the installed database and the
same counters as the first. Assume the scan frames agree on nested
query sources without initial images. Then for any rule-free DELETE,
clock, parameters and initial and companion images, the second
{name}`SqlState.statementRun` is the first run with the installation
applied via {name}`StatementRun.mapTarget`. Unknown counters do not
invalidate the equality. No claim follows for failed premises.

Proof sketch: missing the target preserves its lookup and commutes
with setting its rows. Apply {name}`runStatement_delete_mapTarget`
under the common counter gate. -/
theorem SqlState.statementRun_delete_install (f : Lookup) (i : RowImage)
    (s t : SqlState) (target : Nat)
    (miss : ∀ obj, s.database.catalog[target]? = some obj → f i obj.name = none)
    (db : t.database = LayoutAssignment.database f i s.database)
    (counts : t.counters = s.counters)
    (clock : Int) (params : List Value) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subs : List Resolved.Query) (a b : Database)
    (reads : ∀ q ∈ subs, Resolved.Query.Agrees b a none none q)
    (initial prior : Option Database) (images others : Option (Schemas Database)) :
    let stmt := Resolved.Statement.delete target filter returning subs none
    SqlState.statementRun t clock params stmt prior b others =
      (SqlState.statementRun s clock params stmt initial a images).mapTarget (LayoutAssignment.database f i) := by
  simp only [statementRun, counts]
  rw [db, runStatement_delete_mapTarget (LayoutAssignment.database f i) s.database target
    (database_table_at miss) (database_setRows miss) clock _ params filter returning subs
    a b reads initial prior images others]
  rfl

/-- For any rule-free UPDATE or DELETE, any state and run, and any
transformations of the live and saved databases, suppose the scan
frames agree on target lookup and all nested query sources without
initial images. Then {name}`Output.ofStep` with the transformed
state and run, second scan frame and corresponding {name}`advanceRun`
equals the original result using the first frame. This includes
RETURNING, change counts, errors and unmodeled outcomes. Agreement
of the run itself is a separate obligation.

Proof sketch: transport the transition through the two image maps.
The target and nested sources fix row selection and RETURNING values.
The transition retains its error and the run retains its counts. -/
theorem Output.ofStep_update_delete_advanceRun (live saved : Database → Database)
    (index : Nat) (clock : Int) (params : List Value)
    {target : Nat} {filter : Option Resolved.Expr} {returning : List (Resolved.Expr × String)}
    {subs : List Resolved.Query} {stmt : Resolved.Statement}
    (write : (∃ assignments, stmt = .update target assignments filter returning subs none) ∨
      stmt = .delete target filter returning subs none)
    (state : SqlState) (a b : Database) (same : b.table target = a.table target)
    (nested : ∀ sub ∈ subs, Resolved.Query.Agrees b a none none sub) (run : StatementRun) :
    let changed := state.mapImages live saved
    let mapped := run.mapTarget live
    Output.ofStep clock params stmt { changed with database := b } mapped
        (advanceRun index stmt changed mapped) =
      Output.ofStep clock params stmt { state with database := a } run
        (advanceRun index stmt state run) := by
  dsimp only
  rw [advanceRun_mapImages live saved index _ (by rcases write with ⟨_, rfl⟩ | rfl <;> simp)]
  generalize advanceRun index stmt state run = tr
  rcases write with ⟨_, rfl⟩ | rfl <;>
    simp only [Output.ofStep, statementOutput, SqlTransition.haltError_mapImages, same,
      SqlState.mapImages, StatementRun.mapTarget,
      Resolved.statementContext_agrees clock _ params b a subs none none nested] <;>
    cases tr with
    | next => rfl
    | halt o => cases o <;> rfl

end Belay.Sqlite.Model
