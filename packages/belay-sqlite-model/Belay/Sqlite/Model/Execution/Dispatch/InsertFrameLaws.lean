module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
public import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Catalog
import Belay.Sqlite.Model.Mutation
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Transfer an ordinary rule-free INSERT SELECT across unrelated
changes to the database. Keep each alternative paired with its own
counts, error and reached database. -/

namespace Belay.Sqlite.Model

/-- Transform the database carried by an effect. On failure retain the
error and transform the database reached before the failure. Use the
identity function to keep both branches unchanged. Both paths need the
change because an error can leave earlier writes visible. -/
@[expose] def Effect.mapTarget (f : Database → Database) : Effect → Effect
  | .ok db => .ok (f db)
  | .error (e, db) => .error (e, f db)

/-- Apply one database transformation to the main effect and to
each alternative effect in order. For example, a failed alternative
retains its own reached database after the transformation. Readiness,
counts, written rows and companion images stay fixed so a later
choice of outcome sees the same evidence for each possible order. -/
@[expose] def StatementRun.mapTarget (f : Database → Database) (run : StatementRun) : StatementRun :=
  { run with effect := Effect.mapTarget f run.effect
             alternatives := run.alternatives.map fun alt =>
               { alt with effect := Effect.mapTarget f alt.effect } }

/-- Changing the reached database preserves {name}`Effect.isModeled`
for every effect because the error is unchanged. -/
private theorem modeled (f : Database → Database) (e : Effect) :
    (Effect.mapTarget f e).isModeled = e.isModeled := by
  cases e with
  | ok => rfl
  | error p => cases p; rfl

/-- Changing effect databases preserves the transfer readiness test
for every rowid requirement because success and written rows agree. -/
private theorem transfer (f : Database → Database) (r : StatementRun) (ids : Option (List Int)) :
    insertSelectTransferReady ids (r.mapTarget f) = insertSelectTransferReady ids r := by
  simp only [insertSelectTransferReady, StatementRun.mapTarget]
  cases r.effect with
  | ok => cases ids <;> rfl
  | error p => cases p; cases ids <;> rfl

/-- For every transformation of a target database, assume it
preserves the catalog and commutes with setting arbitrary rows at the
target position. Fix the time, context, target table, cells, clauses,
algorithm, plain flag and one source production. Without write rules,
{name}`insertSelectOutcome` on the transformed database gives the original
run with {name}`StatementRun.mapTarget` applied, for any companion images
on either side. There is no conclusion when a premise fails.

Proof sketch: the catalog determines the same keys and policy, so
the stream, summary and counts agree. Apply the row replacement law
both on success and when a failing write reaches a partial result.
A source failure that rolls back the rows keeps the transformed input. -/
theorem insertSelectOutcome_mapTarget (f : Database → Database) (db : Database) (target : Nat)
    (catalog : (f db).catalog = db.catalog)
    (set : ∀ rows, (f db).setRows target rows = f (db.setRows target rows))
    (clock : Int) (ctx : Resolved.EvalContext) (table : Table)
    (cells : List Resolved.SourceCell) (clauses : List Resolved.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (plain : Bool) (prod : SourceProduction)
    (images others : Option (Schemas Database)) :
    insertSelectOutcome clock ctx (f db) target table cells clauses algorithm none plain prod others =
      (insertSelectOutcome clock ctx db target table cells clauses algorithm none plain prod images).mapTarget f := by
  simp only [insertSelectOutcome, Database.keys_eq, catalog, Option.map_none, StatementRun.withKeys,
    set, StatementRun.mapTarget, List.map_nil]
  split <;> repeat' first | rfl | split

/-- For every transformation of a database, assume the catalog and target
lookup are preserved and setting any rows at the target commutes with
the transformation. Take two scan frames with equal catalogs and
agreement on all {name}`Resolved.Query.dependencies` without initial images.
For arbitrary clock, counters, parameters, target, cells, query, clauses,
returning expressions, conflict algorithm, nested queries and companion
images, the rule-free {name}`insertSelectRun` on the transformed database
and second frame equals the original run under {name}`StatementRun.mapTarget`.
This includes missing targets, incomplete production, errors and every
alternative in order. No claim follows for write rules or failed premises.

Proof sketch: agreement gives the same nested context, transfer decision
and ordered source productions. Apply {name}`insertSelectOutcome_mapTarget`
to each. The readiness checks inspect only preserved fields. -/
theorem insertSelectRun_mapTarget (f : Database → Database) (db : Database) (target : Nat)
    (catalog : (f db).catalog = db.catalog)
    (same : (f db).table target = db.table target)
    (set : ∀ rows, (f db).setRows target rows = f (db.setRows target rows))
    (clock : Int) (counts : Counters) (params : List Value)
    (cells : List Resolved.SourceCell) (q : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subs : List Resolved.Query) (a b : Database)
    (source : b.catalog = a.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees b a none none)
    (images others : Option (Schemas Database)) :
    insertSelectRun clock counts params target cells q clauses returning algorithm subs none
      (f db) b others =
      (insertSelectRun clock counts params target cells q clauses returning algorithm subs none
        db a images).mapTarget f := by
  obtain ⟨own, nested⟩ := (q.dependencies_iff ..).mp reads
  simp only [insertSelectRun, same, catalog, Resolved.statementContext_agrees clock counts params
    b a subs none none nested, recordTransfer_agrees _ _ q _ _ _ catalog source own,
    RecordTransfer.productions_agrees _ q _ _ source own]
  split
  · rfl
  · split
    · rfl
    · rfl
    · simp only [insertSelectOutcome_mapTarget f db target catalog set clock _ _ _ _ _ _ _ images others,
        transfer]
      simp only [StatementRun.mapTarget, List.map_map, List.all_map, Function.comp_def, modeled, Option.isNone_none, ↓reduceIte]

namespace LayoutAssignment

/-- For every lookup, image, database and position, if the lookup misses
the catalog object there whenever it exists, {name}`database` preserves
the {name}`Database.table` result, including absence. A lookup hit gives
no conclusion. Proof sketch: inspect the catalog position and the
corresponding row list in the indexed map. -/
theorem database_table_at {db : Database} {f : Lookup} {i : RowImage} {target : Nat}
    (miss : ∀ obj, db.catalog[target]? = some obj → f i obj.name = none) :
    (database f i db).table target = db.table target := by
  simp only [database, Database.table_eq, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases pos : db.catalog[target]? with
  | none => simp
  | some obj => simp [miss obj pos]

/-- For any lookup, image, database and position, if the lookup misses
the catalog object there whenever it exists, applying {name}`database`
commutes with {name}`Database.setRows` there for all replacement rows.
A lookup hit gives no conclusion. Proof sketch: compare every row
position. The two operations touch disjoint entries. -/
theorem database_setRows {db : Database} {f : Lookup} {i : RowImage} {target : Nat}
    (miss : ∀ obj, db.catalog[target]? = some obj → f i obj.name = none) (rows : List Row) :
    (database f i db).setRows target rows = database f i (db.setRows target rows) := by
  simp only [database, Database.setRows_eq]
  congr 1
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_set, List.length_mapIdx, List.getElem?_mapIdx]
  by_cases same : target = index
  · subst index
    cases pos : db.catalog[target]? with
    | none => simp
    | some obj => simp [miss obj pos]
  · simp [same]

end LayoutAssignment

/-- For every rule-free INSERT SELECT with arbitrary inputs and
companion images, let a layout lookup miss the target's catalog name
in the chosen image whenever that object exists. Suppose the two scan
frames have equal catalogs and agree on every query dependency, including
nested queries. Then {name}`insertSelectRun` after installing the lookup
on the database equals {name}`StatementRun.mapTarget` of the original run
with the same installation. This covers all ordered alternatives,
including failed writes. Missing assumptions impose no condition.

Proof sketch: {name}`LayoutAssignment.database` retains the catalog.
Use {name}`LayoutAssignment.database_table_at` and
{name}`LayoutAssignment.database_setRows` for the target conditions in
{name}`insertSelectRun_mapTarget`. -/
theorem insertSelectRun_install (f : LayoutAssignment.Lookup) (i : RowImage)
    (db : Database) (target : Nat)
    (miss : ∀ obj, db.catalog[target]? = some obj → f i obj.name = none)
    (clock : Int) (counts : Counters) (params : List Value)
    (cells : List Resolved.SourceCell) (q : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subs : List Resolved.Query) (a b : Database)
    (source : b.catalog = a.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees b a none none)
    (images others : Option (Schemas Database)) :
    insertSelectRun clock counts params target cells q clauses returning algorithm subs none
      (LayoutAssignment.database f i db) b others =
      (insertSelectRun clock counts params target cells q clauses returning algorithm subs none
        db a images).mapTarget (LayoutAssignment.database f i) :=
  insertSelectRun_mapTarget _ _ _ rfl (LayoutAssignment.database_table_at miss)
    (LayoutAssignment.database_setRows miss) clock counts params cells q clauses returning
    algorithm subs a b source reads images others

/-- For every run and transformation, taking the main run followed
by all alternatives after {name}`StatementRun.mapTarget` gives exactly
the list obtained by applying that transformation to each run in the
original list. Empty alternative lists are included.
Proof sketch: compose the list maps and unfold the alternative conversion. -/
theorem StatementRun.mapTarget_runs (r : StatementRun) (f : Database → Database) :
    (r.mapTarget f :: (r.mapTarget f).alternatives.map Alternative.toRun) =
      (r :: r.alternatives.map Alternative.toRun).map (StatementRun.mapTarget f) := by
  simp only [mapTarget, List.map_cons, List.map_map, Function.comp_def, Alternative.toRun, List.map_nil]

/-- For every pair of states with equal counters and the second database
obtained by applying a row lookup to the first, assume that lookup misses
the target object whenever present. Suppose the scan frames have equal
catalogs and agree on the query and nested dependencies. For all other
inputs to a rule-free INSERT SELECT without an initial image,
{name}`SqlState.statementRun` on the second state gives
{name}`StatementRun.mapTarget` of the original run with that installation.
This includes the counter readiness gate. There is no conclusion without
these hypotheses.

Proof sketch: the common counters supply equal views and readiness checks.
Use {name}`insertSelectRun_install` for the ordinary write. -/
theorem SqlState.statementRun_insertSelect_install (f : LayoutAssignment.Lookup) (i : RowImage)
    (s t : SqlState) (target : Nat)
    (miss : ∀ obj, s.database.catalog[target]? = some obj → f i obj.name = none)
    (db : t.database = LayoutAssignment.database f i s.database)
    (counts : t.counters = s.counters)
    (clock : Int) (params : List Value)
    (cells : List Resolved.SourceCell) (q : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subs : List Resolved.Query) (a b : Database)
    (source : b.catalog = a.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees b a none none)
    (images others : Option (Schemas Database)) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs none
    t.statementRun clock params stmt none b others =
      (s.statementRun clock params stmt none a images).mapTarget (LayoutAssignment.database f i) := by
  simp only [statementRun, runStatement, counts]
  rw [db, insertSelectRun_install f i s.database target miss
    clock _ params cells q clauses returning algorithm subs a b source reads images others]
  rfl

end Belay.Sqlite.Model
