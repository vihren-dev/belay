import BelaySqlite.WriteSource
import BelaySqlite.WriteResult

set_option doc.verso true

/-! A selected source is immutable for the duration of a write.
The consumer sees only its prefix and the pending fault, if any. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Write one source production. A conflict ends demand before a pending
source error. If every row succeeded, a later source error undoes the
statement but can still change the last inserted rowid. With triggers
or enforced keys, use the row engine's trace and counter updates. -/
def consume (clock : Int) (ctx : Resolved.EvalContext) (db : Database) (target : Nat)
    (table : Table) (cells : List Resolved.SourceCell) (clauses : List Resolved.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (rules : Option Resolved.WriteRules) (plain : Bool)
    (source : SourceProduction) : StatementRun :=
  let keys := db.keys target table
  let policy := db.catalog.writePolicy target table.shape algorithm
  let values := insertSelectRows ctx table.shape.columns cells source.rows
  let steps := LiteralData.upsertSteps ctx keys policy clauses table values
  let pending := source.failure.map SourceFailure.toError
  let summary := LiteralData.upsertSummary table steps
  let reason := match summary with
    | .error (e, _, _) => some e
    | .ok _ => pending
  let effect : Belay.Sqlite.Model.Effect := match summary with
    | .error (e, reached, _) => .error (e, db.setRows target reached.rows)
    | .ok (result, _) => match pending with
      | none => .ok (db.setRows target result.rows)
      | some e => .error (e, db)
  let run := StatementRun.withKeys effect (LiteralData.upsertReady keys table clauses values steps)
    (LiteralData.upsertCounts keys clauses table.shape steps reason)
    (rules.map fun r => insertKeys r clock target policy clauses values db plain algorithm true pending)
  { run with keyRows := run.keyRows <|> some (LiteralData.upsertWritten steps) }

/-- If SQLite can use direct transfer, require that the chosen write
preserves the source rowids. A different allocation leaves a gap. -/
def transfer (ids : Option (List Int)) (run : StatementRun) : Bool :=
  match ids, run.effect with
  | none, _ => true
  | some _, .error _ => false
  | some source, .ok _ => (run.keyRows.getD []).map (·.rowid) == source

/-- Test the transfer rule on the main run. All additional orders
must be supported and produce a modeled effect. An absent production
prevents a complete listing, even when another order succeeds. -/
def complete (ids : Option (List Int)) (runs : List (Option StatementRun)) : Bool :=
  match runs with
  | some main :: rest => main.ready && transfer ids main &&
      rest.all (·.any fun (r : StatementRun) => r.ready && r.effect.isModeled)
  | [] | none :: _ => false

/-- Check a complete listing against the transfer optimization on its
first run. If coverage is incomplete, keep the stop and each independently
checked witness. Trigger and foreign-key rules require a single production.
The input carries one optional run per distinct source order. -/
def branches (hasRules : Bool) (ids : Option (List Int))
    (runs : List (Option StatementRun)) : List (Option StatementRun) :=
  if hasRules && runs.length != 1 then [none] else
  if complete ids runs then runs
  else if hasRules then [none]
  else none :: runs.filter (·.any fun (r : StatementRun) => r.ready && r.effect.isModeled && transfer ids r)

/-- The selected source order has no supported write. Keep the same
statement index in the execution and the description of its outcomes. -/
def sourceOrderGap (key : Decision) : String :=
  s!"Statement {key.statement} cannot model this INSERT source order. Simplify the source SELECT."

/-- Select one complete attempt before delivering any rows. An absent
entry stops just that branch. Use the list from {name}`branches` to
include partial witnesses without dropping the stop. -/
def select (key : Decision) (runs : List (Option StatementRun))
    (write : StatementRun → Program Ops BelaySqlite.Effect) : Program Ops BelaySqlite.Effect :=
  match runs with
  | [] => .gap s!"Statement {key.statement} has no INSERT source run. Check the source SELECT."
  | first :: rest =>
    (Read.selectOne key first rest).bind fun
      | none => .gap (sourceOrderGap key)
      | some run => write run

/-- Evaluate INSERT SELECT against the starting image. Pull from an
independent source. Collect before writing when the source observes its
target or the statement needs a temporary table. Reserve the first site
for source selection and later sites for RETURNING. -/
def insertQuery (key : Decision) (now : Int) (counters : Counters) (parameters : List Value)
    (db : Database) (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query)
    (rules : Option Resolved.WriteRules) : Program Ops BelaySqlite.Effect :=
  match db.table target with
  | none => .gap s!"Statement {key.statement} has no INSERT target. Check the destination table."
  | some table =>
    let ctx := Resolved.statementContext now counters parameters db subs
    let collect := Resolved.Statement.collectsSource target q subs returning rules
    if !(Resolved.subqueriesPlain subs && Resolved.cellsReady ctx [Resolved.fixedCells cells] &&
        upsertJsonReady clauses returning) then
      .gap s!"Statement {key.statement} cannot evaluate this INSERT. Simplify its expressions or subqueries."
    else
      let orders := (attempts ctx q db (!collect)).getD []
      let ids := insertSelectTransferRowids target cells q table db rules db
      let run := consume now ctx db target table cells clauses algorithm rules subs.isEmpty
      let runs := orders.eraseDups.map (Option.map run)
      select key (branches rules.isSome ids runs) fun chosen =>
        emit { key with site := key.site + 1 } (returningRows ctx returning chosen fun _ => [])

end BelaySqlite.Write
